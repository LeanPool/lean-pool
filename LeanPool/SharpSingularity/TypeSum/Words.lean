/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Section2.TwistGroup
public import LeanPool.SharpSingularity.Section2.TypeBound

/-!
# The twisted sum as a sum over labelled words

For the pairing matrix `A_σ`, the twisted Fourier sum `T_k(A_σ)` of (3) is a sum over words
`t : [n] → ℤ/q × ℤ/q` (the pair `(x_i, y_i)` at each vertex) of the gate times the product of the
half weights `twPhi` over stubs. Averaging over `σ` gives, word by word, the quantity bounded by
the type bound of Section 2; with Lemma 2.1 (`coset_gap`) transported to labels this gives the
per-word bound for far types.
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix Complex

variable {n d : ℕ}

theorem quadForm_pairMat (σ : Equiv.Perm (Fin n × Fin d)) {q : ℕ} (x : Fin n → ZMod q) :
    quadForm (pairMat σ) x = ∑ s : Fin n × Fin d, ((x s.1).val : ℤ) * ((x (σ s).1).val : ℤ) := by
  set X : Fin n → ℤ := fun i => ((x i).val : ℤ)
  have h := dotProduct_pairMat (R := ℤ) σ X X
  rw [← h]
  simp only [quadForm, dotProduct, mulVec, map_apply, Int.cast_id, mul_sum, X]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem twistSum_pairMat_eq {q : ℕ} [NeZero q] (σ : Equiv.Perm (Fin n × Fin d))
    (g : (Fin n → ZMod q) → ℂ) (k : ZMod q) :
    twistSum (pairMat σ) q g k = ((q : ℂ) ^ n)⁻¹ * ∑ t : Fin n → ZMod q × ZMod q,
      g (fun i => (t i).1) * ∏ s : Fin n × Fin d, twPhi q k.val (t s.1) (t (σ s).1) := by
  unfold twistSum
  congr 1
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ZMod q) (fun _ => ZMod q)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, twPhi]
  rw [prod_mul_distrib, mul_assoc]
  congr 2
  · rw [dotProduct_pairMat, addChar_map_sum]
  · rw [quadForm_pairMat, mul_sum, Int.cast_sum, addChar_map_sum]
    refine prod_congr rfl fun s _ => ?_
    congr 2
    ring

theorem twistForm_one_eq {q : ℕ} [NeZero q] (g : (Fin n → ZMod q) → ℂ) (k : ZMod q) :
    twistForm n d q g (fun _ => 1) k = ((q : ℂ) ^ n)⁻¹ * ∑ t : Fin n → ZMod q × ZMod q,
      g (fun i => (t i).1) *
        pairExpC n d (fun σ => ∏ s : Fin n × Fin d, twPhi q k.val (t s.1) (t (σ s).1)) := by
  unfold twistForm
  simp_rw [twistSum_pairMat_eq, ofReal_one, one_mul]
  rw [pairExpC_const_mul, pairExpC_sum]
  simp_rw [pairExpC_const_mul]

/-- Lemma 2.1 transported along a relabelling `Λ ≃ G` with `W = φ(a,b) φ(b,a)` on labels. -/
theorem coset_gap_labels {Λ G : Type*} [Fintype Λ] [AddCommGroup G] [Fintype G]
    (e : Λ ≃ G) {W : G → G → ℂ} (hW : IsBichar W) (φ : Λ → Λ → ℂ)
    (hφ : ∀ a b, W (e a) (e b) = φ a b * φ b a) {π : Λ → ℝ} (hπ0 : ∀ a, 0 ≤ π a)
    (hπ1 : ∑ a, π a = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfar : IsFar W (fun g => π (e.symm g)) δ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (ζ : Λ → ℂ) (hζ : ∀ a, ‖ζ a‖ = 1) :
    ‖∑ a, ∑ b, φ a b * φ b a * (((π a * π b) ^ (1 - u) : ℝ) : ℂ) * ζ a * ζ b‖ ≤
      (1 - (δ / 1000) ^ 2) ^ (min (2 * u) (1 - 2 * u)) * (Fintype.card Λ : ℝ) ^ u := by
  classical
  have h := coset_gap hW (π := fun g => π (e.symm g)) (fun g => hπ0 _)
    (by rw [Equiv.sum_comp e.symm π]; exact hπ1) hδ0 hδ1 hfar hu0 hu1
    (fun g => ζ (e.symm g)) (fun g => hζ _)
  rw [Fintype.card_congr e]
  refine le_of_eq_of_le ?_ h
  congr 1
  refine Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b => ?_
  simp only [Equiv.symm_apply_apply, hφ]

/-- **The per-word bound for a far type.** -/
theorem far_word_bound {Λ G : Type*} [Fintype Λ] [DecidableEq Λ] [AddCommGroup G] [Fintype G]
    (hd : 2 ≤ d) {N : ℕ} (hN0 : 0 < N) (hN : Even (N * d)) (e : Λ ≃ G)
    {W : G → G → ℂ} (hW : IsBichar W) (φ : Λ → Λ → ℂ) (hφ : ∀ a b, W (e a) (e b) = φ a b * φ b a)
    (t : Fin N → Λ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfar : IsFar W (fun g => (cnt t (e.symm g) : ℝ) / N) δ) :
    ‖pairExpC N d (fun σ => ∏ s : Fin N × Fin d, φ (t s.1) (t (σ s).1))‖ ≤
      ((1 - (δ / 1000) ^ 2) ^ (min (2 * (1 / (d : ℝ))) (1 - 2 * (1 / (d : ℝ)))) *
          (Fintype.card Λ : ℝ) ^ (1 / (d : ℝ))) ^ (N * d / 2) *
        (Real.exp 1 * (Real.exp 1 * Real.sqrt d) ^ (univ.filter fun a => cnt t a ≠ 0).card *
          ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ))) := by
  classical
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hu1 : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
  have hε : 0 ≤ 1 - (δ / 1000) ^ 2 := by
    have : δ / 1000 ≤ 1 := by linarith
    have : 0 ≤ δ / 1000 := by positivity
    nlinarith
  have hB0 : 0 ≤ (1 - (δ / 1000) ^ 2) ^ (min (2 * (1 / (d : ℝ))) (1 - 2 * (1 / (d : ℝ)))) *
      (Fintype.card Λ : ℝ) ^ (1 / (d : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg hε _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hπ1 : ∑ a, (cnt t a : ℝ) / N = 1 := by
    rw [← sum_div, ← Nat.cast_sum, sum_cnt, div_self hN0'.ne']
  have key := word_type_bound hd hN0 hN φ t _ hB0 (fun ζ hζ =>
    coset_gap_labels e hW φ hφ (π := fun a => (cnt t a : ℝ) / N) (fun a => by positivity)
      hπ1 hδ0 hδ1 hfar hu0 hu1 ζ hζ)
  unfold pairExpC
  rw [norm_div, Complex.norm_natCast]
  exact key

end SharpSingularity
