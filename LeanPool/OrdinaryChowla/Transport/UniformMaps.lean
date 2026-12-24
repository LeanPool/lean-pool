/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Native

/-! # Uniform height costs for coefficientwise maps and product pairs -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Transport

theorem cap_upper (B : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (cap B u : ℝ) ≤ Real.exp ((u + B) ^ B + 1) :=
  ceil_exp_le_exp_add_one (by positivity)

lemma mapCap_dim_le (s d m H D : ℕ) (hh : 1 ≤ H) :
    mapCap s d m H D ≤ mapCap s (max d m) (max d m) H D := by
  apply max_le_max
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  · apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right hh (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)))

lemma mapCap_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ d m D : ℕ, (d : ℝ) ≤ u →
      (m : ℝ) ≤ u → (D : ℝ) ≤ Real.exp u →
      mapCap s d m ⌈Real.exp u⌉₊ D ≤ cap C u := by
  obtain ⟨B, _, h⟩ := (Cost.input.mapCap s).bound
  let Q : Polynomial ℕ := (Polynomial.X + 1 + Polynomial.C B) ^ B
  obtain ⟨C, hC, hQ⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro u hu d m D hd hm hb
  have hu' : u ≤ u + 1 := le_add_of_nonneg_right zero_le_one
  have hdm : (↑(max d m) : ℝ) ≤ u + 1 := by
    rw [Nat.cast_max]
    exact (max_le hd hm).trans hu'
  have hv := h ⟨max d m, ⌈Real.exp u⌉₊, D, u + 1, hu.trans hu', hdm,
    ceil_exp_le_exp_add_one hu, hb.trans (Real.exp_le_exp.mpr hu')⟩
  have hq := hQ u hu
  simp only [Q, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom] at hq
  apply (mapCap_dim_le _ _ _ _ _ (one_le_ceil_exp u)).trans
  exact Nat.cast_le.mp (hv.trans ((Real.exp_le_exp.mpr hq).trans (Nat.le_ceil _)))

theorem Quality.by_degree_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] [Fintype ι] [Fintype κ]
      {t D : ℕ} {F : NilpotentLieFiltration L s} {B : NilpotentLieFiltration M t}
      {e : Basis ι ℚ L} {f : Basis κ ℚ M} {N u : ℝ}
      {a r : Orbit F.realification} {x y : Orbit B.realification},
      0 ≤ N → 0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (Fintype.card κ : ℝ) ≤ u →
      (D : ℝ) ≤ Real.exp u → Quality F e N D a r →
      ∀ S : ℕ → L →ₗ[ℚ] M,
      (∀ j, j ≤ s → ∀ i k, rationalLogHeight (f.repr (S j (e i)) k) ≤ u) →
      ByDegree S a x → ByDegree S r y → Quality B f N (cap C u) x y := by
  obtain ⟨C, hC, h⟩ := mapCap_uniform s
  refine ⟨C, hC, ?_⟩
  intro L M ι κ _ _ _ _ _ _ t D F B e f N u a r x y hN hu hd hm hb ha S hs hx hy
  exact (ha.by_degree hN S (fun j hj i k => rationalHeightLE_ceil_exp (hs j hj i k))
    hx hy).mono (h u hu _ _ _ hd hm hb)

lemma productCap_uniform (C K : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ u : ℝ, 0 ≤ u → ∀ d D : ℕ, (d : ℝ) ≤ u → (D : ℝ) ≤ Real.exp u →
      productCap C K d (nativeHeight u) D ≤ cap B u := by
  obtain ⟨J, _, h⟩ := (Cost.input.product C K).bound
  let Q : Polynomial ℕ := ((Polynomial.X + Polynomial.C 3) ^ 11 + 1 + Polynomial.C J) ^ J
  obtain ⟨B, hB, hQ⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨B, hB, ?_⟩
  intro u hu d D hd hb
  have hq : 1 ≤ u + 3 := by linarith
  have hl : u ≤ (u + 3) ^ 11 + 1 :=
    (show u ≤ u + 3 by linarith).trans ((le_self_pow₀ hq (by decide)).trans
      (le_add_of_nonneg_right zero_le_one))
  have hv := h ⟨d, nativeHeight u, D, (u + 3) ^ 11 + 1, hu.trans hl, hd.trans hl,
    nativeHeight_le hu,
    hb.trans (Real.exp_le_exp.mpr hl)⟩
  have hq' := hQ u hu
  simp only [Q, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom, Nat.cast_ofNat] at hq'
  exact Nat.cast_le.mp (hv.trans ((Real.exp_le_exp.mpr hq').trans (Nat.le_ceil _)))

theorem Quality.product_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {N u : ℝ} {X : ℕ}
      {a r x y : Orbit D.filtration.realification},
      0 < N → D.GeometryComplexityLE u → (X : ℝ) ≤ Real.exp u →
      Quality D.filtration D.basis N X a r → Quality D.filtration D.basis N X x y →
      Quality D.filtration D.basis N (cap C u) (a * x) (r * y) := by
  obtain ⟨K, hK⟩ := native_operations_exist s
  obtain ⟨C, hC, h⟩ := productCap_uniform K K
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D N u X a r x y hN hD hx h₁ h₂
  have h₁' : Quality D.filtration D.basis N X a y := ⟨h₁.1, h₂.2⟩
  have h₂' : Quality D.filtration D.basis N X x r := ⟨h₂.1, h₁.2⟩
  exact ((hK D u hD).prod hN h₁' h₂').mono
    (h u ((Nat.cast_nonneg d).trans hD.1) d X hD.1 hx)

end Chowla.Transport
