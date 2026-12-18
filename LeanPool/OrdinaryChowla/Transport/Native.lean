/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.CoefficientMaps
public import LeanPool.OrdinaryChowla.Transport.Costs
public import LeanPool.OrdinaryChowla.Transport.Envelope
public import LeanPool.OrdinaryChowla.Transport.Images
public import LeanPool.OrdinaryChowla.Transport.Products

/-! # Uniform progression transport in the original nilmanifold basis -/

@[expose] public section
noncomputable section

/-! ## Multiplication in a rational basis not adapted to the layers -/

section

open Module OAI.Erdos3

namespace Chowla.Transport

lemma Cost.mapCap {f : Data → ℕ} (h : Cost f) (s : ℕ) :
    Cost (fun u => Transport.mapCap s u.d u.d u.H (f u)) := by
  unfold Transport.mapCap
  simp only [pow_mul]
  exact ((dim.mul height).mul h).sup (((height.pow (s + 1)).dim_pow.dim_pow).mul h)

lemma product_rebased (s C K : ℕ) :
    ∃ B, ∀ d H D, mapCap s d d H (productCap C K d H (mapCap s d d H D)) ≤
      productCap B B d H D := by
  obtain ⟨B, _, h⟩ := (((Cost.input.mapCap s).product C K).mapCap s).bound
  refine ⟨B, ?_⟩
  intro d H D
  obtain ⟨hp, hd, hh, _, hb⟩ := parameter_bounds d H D
  have he := h ⟨d, H, D, parameter d H D, zero_le_one.trans hp, hd, hh, hb⟩
  exact (Nat.cast_le.mp (he.trans (Nat.le_ceil _))).trans
    ((le_max_left _ _).trans (le_max_right _ _))

/-- Integral height bound for the native construction. -/
def nativeHeight (p : ℝ) := ⌈Real.exp ((p + 3) ^ 11)⌉₊

lemma nativeHeight_le {p : ℝ} (hp : 0 ≤ p) :
    (nativeHeight p : ℝ) ≤ Real.exp ((p + 3) ^ 11 + 1) :=
  ceil_exp_le_exp_add_one (pow_nonneg (by linarith) _)

lemma nativeHeight_ge {p : ℝ} (hp : 0 ≤ p) :
    ⌈Real.exp p⌉₊ ≤ nativeHeight p ∧ ⌈Real.exp ((p + 2) ^ 4)⌉₊ ≤ nativeHeight p := by
  have hq : 1 ≤ p + 3 := by linarith
  refine ⟨Nat.ceil_mono (Real.exp_le_exp.mpr ?_), Nat.ceil_mono (Real.exp_le_exp.mpr ?_)⟩
  · exact (show p ≤ p + 3 by linarith).trans (le_self_pow₀ hq (by decide))
  · exact (pow_le_pow_left₀ (by linarith : 0 ≤ p + 2) (by linarith : p + 2 ≤ p + 3) 4).trans
      (pow_le_pow_right₀ hq (by decide))

theorem native_operations_exist (s : ℕ) :
    ∃ B : ℕ, ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      D.GeometryComplexityLE p →
      Operations D.filtration D.basis (productCap B B d (nativeHeight p)) := by
  obtain ⟨C, K, ho⟩ := operations_exist s
  obtain ⟨B, hB⟩ := product_rebased s C K
  refine ⟨B, ?_⟩
  intro L _ _ d D p hD
  have hp := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have hq : 1 ≤ p + 3 := by linarith
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p := by simpa using hD.1
  obtain ⟨b, w, _, _, _, hf, hb, hi, hbr⟩ :=
    D.filtration.exists_bounded_sorted_adapted_basis_logHeight D.basis
      (fun i => D.layerBasis i) (fun i => (D.layerBasis i).span_eq)
      hp hd hD.2.2.2 hD.2.2.1
  have hH : 1 ≤ nativeHeight p := one_le_ceil_exp _
  have hbe (i j) : RationalHeightLE (D.basis.repr (b i) j) (nativeHeight p) :=
    rationalHeightLE_ceil_exp ((hb i j).trans ((show p + 1 ≤ p + 3 by linarith).trans
      (le_self_pow₀ hq (by decide))))
  have hei (i j) : RationalHeightLE (b.repr (D.basis i) j) (nativeHeight p) :=
    rationalHeightLE_ceil_exp ((hi i j).trans (pow_le_pow_right₀ hq (by decide)))
  have hcard : Fintype.card (Fin (finrank ℚ L)) = d := by
    simp only [Fintype.card_fin, finrank_eq_card_basis D.basis]
  have h' := ho D.filtration b w hf _ hH
    (fun i j k => rationalHeightLE_ceil_exp (hbr i j k))
  rw [hcard] at h'
  refine ⟨fun X => le_max_left _ _, ?_, ?_⟩
  · intro N X a r x y hN ha hx
    have ha' := ha.rebase hN.le b hei
    have hx' := hx.rebase hN.le b hei
    rw [hcard, Fintype.card_fin] at ha' hx'
    have hxy := (h'.prod hN ha' hx').rebase hN.le D.basis hbe
    rw [hcard, Fintype.card_fin] at hxy
    exact hxy.mono (hB d _ X)
  · intro N X P p x y hN hP hp b h
    exact h.progression hN hP hp b

end Chowla.Transport

end

open Module OAI.Erdos3 Filter

namespace Chowla.Transport
open Chowla.Sieve

lemma native_envelope_bound (s C : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p : ℝ, 0 ≤ p → ∀ d D : ℕ, (d : ℝ) ≤ p → (D : ℝ) ≤ Real.exp p →
      envelope s C C d (nativeHeight p) D ≤ cap B p := by
  obtain ⟨K, _, h⟩ := envelope_bound s C C
  let R : Polynomial ℕ :=
    ((Polynomial.X + Polynomial.C 3) ^ 11 + 1 + Polynomial.C K) ^ K
  obtain ⟨B, hB, hR⟩ := exists_natPolynomial_eval_budget R
  refine ⟨B, hB, ?_⟩
  intro p hp d D hd hb
  have hq : 1 ≤ p + 3 := by linarith
  have hl : p ≤ (p + 3) ^ 11 + 1 :=
    (show p ≤ p + 3 by linarith).trans ((le_self_pow₀ hq (by decide)).trans
      (le_add_of_nonneg_right zero_le_one))
  have he := h _ (hp.trans hl) d _ D (hd.trans hl) (nativeHeight_le hp)
    (hb.trans (Real.exp_le_exp.mpr hl))
  have hR' := hR p hp
  simp only [R, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom, Nat.cast_ofNat] at hR'
  exact Nat.cast_le.mp (he.trans ((Real.exp_le_exp.mpr hR').trans (Nat.le_ceil _)))

/-- The input has no requirement that its rational basis be adapted.
The target subspaces may be images of filtration layers in another
nilmanifold of the same complexity, via native_image_spanned. -/
theorem native_factor_uniform {s : ℕ} (hs : 1 ≤ s) :
    ∃ B w : ℕ, 2 ≤ B ∧ 0 < w ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (u : ℝ), 0 ≤ u → ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (A : Target D.filtration),
      D.GeometryComplexityLE u →
      ∀ X : ℕ, (X : ℝ) ≤ Real.exp u →
      (∀ j, Spanned D.basis ⌈Real.exp ((u + 2) ^ 4)⌉₊ (A.space j)) →
      ∀ (P : ℕ) (N : ℝ), 2 ^ ((T * cap B u) ^ w) ≤ P → 1 ≤ N →
        ((2 : ℝ) ^ s + 1) * ((T * cap B u : ℕ) : ℝ) ^ w * (cap B u : ℝ) ^ 2 < N →
        Controlled (progression D.filtration.realification) A.real.group
          (Quality D.filtration D.basis N X)
          (Quality D.filtration D.basis (P * N) (cap B u))
          (Quality D.filtration D.basis N (cap B u)) P T 1 (cap B u) := by
  obtain ⟨C, hC⟩ := native_operations_exist s
  obtain ⟨B, hB, he⟩ := native_envelope_bound s C
  obtain ⟨w, hw, hrec⟩ := prime_recurrence_uniform s
  obtain ⟨T₀, h₀⟩ := eventually_atTop.mp hrec
  refine ⟨B, w, hB, hw, ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  intro u hu L _ _ d D A hD X hX hA P N hp hN hsml
  have hH : 1 ≤ nativeHeight u := one_le_ceil_exp _
  have hF (j : ℕ) := (native_spanned D hD j).mono (nativeHeight_ge hu).1
  have hA' (j : ℕ) := (hA j).mono (nativeHeight_ge hu).2
  have h : Operations D.filtration D.basis (productCap C C (Fintype.card (Fin d))
    (nativeHeight u)) := by
    simpa only [Fintype.card_fin] using hC D u hD
  have hen : envelope s C C (Fintype.card (Fin d)) (nativeHeight u) X ≤ cap B u := by
    simpa only [Fintype.card_fin] using he u hu d X hD.1 hX
  have hr := h₀ _ (hT.trans (Nat.le_mul_of_pos_right _ (cap_pos B u))) P hp
  exact A.factor_of_operations hs hH hF hA' h hr (cap_pos B u) hen hN
    (Nat.lt_two_pow_self.trans_le hp) (by rwa [Nat.cast_pow])

end Chowla.Transport
