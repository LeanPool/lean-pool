/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.Energy
public import LeanPool.OrdinaryChowla.Gram.Choice
public import LeanPool.OrdinaryChowla.Ladder.Step
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Estimating the square of a lowered test -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Band Ladder

variable {H h : ℕ} {S P : Finset ℕ} {W : Waves} {a : Word} {X Y k δ : ℝ}

theorem lowered_center (hp : ∀ p ∈ P, p ≤ H) (hH : 0 < H)
    (hX : H * Y ≤ X) (ha : InWindow X 4 a) (hs : Supported (U P a) 256) :
    ∃ y, Y ≤ y ∧ InWindow y 4 (U P a) := by
  classical
  by_cases h : ∃ n, U P a n ≠ 0
  · let m := Nat.find h
    have hm : U P a m ≠ 0 := Nat.find_spec h
    obtain ⟨s, hw, hs⟩ := hs
    have mem (n) (hn : U P a n ≠ 0) : n ∈ s := by
      by_contra h'
      exact hn (hs n h')
    refine ⟨16 * (m : ℝ), ?_, ?_⟩
    · have h₁ : ∃ p ∈ P, a (p * m) ≠ 0 := by
        by_contra! hf
        exact hm (sum_eq_zero fun p hp => by rw [hf p hp, smul_zero])
      obtain ⟨p, hp', hv⟩ := h₁
      have hl := (ha _ hv).1
      norm_num at hl
      have hpH : (p : ℝ) ≤ H := by exact_mod_cast hp p hp'
      apply le_of_mul_le_mul_left _ (show 0 < (H : ℝ) by positivity)
      linarith only [hX, hl, mul_le_mul_of_nonneg_right hpH (Nat.cast_nonneg (α := ℝ) m)]
    · intro n hn
      have hlow : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n from Nat.find_min' h hn)
      have hu : (n : ℝ) ≤ 256 * m := by exact_mod_cast hw.ratio n (mem n hn) m (mem m hm)
      norm_num
      constructor <;> linarith
  · push Not at h
    exact ⟨Y, le_rfl, fun n hn => False.elim (hn (h n))⟩

theorem scale_product (a : Word) (k : ℝ) :
    Gram.product (k • a) (k • a) = (k ^ 2) • Gram.product a a := by
  funext n
  simp only [Gram.product, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.ofReal_pow]
  ring

variable {R ρ : ℝ}

theorem prime_envelope (hR : 1 ≤ R) (hnet : Gram.LooseNet W (3 * h) R ρ)
    (hh : 3 * R ^ 9 ≤ h) (hl : h ≤ H) (hp : (primes H).Nonempty)
    (hm : (mass (primes H))⁻¹ ≤ R) :
    Gram.HasEnvelope (Gram.products W) (3 * h) (primeError H)
      (Erase.modulus (primes H)) (8 / R + 8 * ρ) := by
  obtain ⟨D, hD, hcard⟩ := hnet
  obtain ⟨E, he, hn⟩ := hD.products
  have hepos : 0 < E.card := card_pos.mpr hn.nonempty
  have hc : Real.log (4 * (E.card : ℝ)) ≤ R :=
    (Real.log_le_log (by positivity : (0 : ℝ) < 4 * E.card)
      (mul_le_mul_of_nonneg_left (show (E.card : ℝ) ≤ (D.card : ℝ) ^ 2 by exact_mod_cast he)
        (by norm_num))).trans hcard
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have ht : R ^ 2 * (1 / R ^ 8 * R ^ 2) ≤ 1 := by
    rw [show R ^ 2 * (1 / R ^ 8 * R ^ 2) = 1 / R ^ 4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hR)
  have hpos : 0 < h := by
    have hw : 0 < (h : ℝ) := lt_of_lt_of_le (by positivity) hh
    exact_mod_cast hw
  have hs := Gram.scale_row hR primes_prime hm
    (Gram.scale_large hR hh (fun p h => hl.trans (mem_primes.mp h).1.1))
  have h := (Gram.independent_envelope hn (by positivity) primes_prime hp
    (q := 1) (b := fun _ => 1) (by decide) (Nat.coprime_one_right _)
    (fun _ => rfl) (by positivity) hs (by positivity) (by positivity) ht
    (B := 2) (C := R) (by norm_num [Erase.periodMean]) (by simpa [Erase.periodMean] using hR)).mono
    (Gram.loose_price hR hc)
  simp only [mul_one] at h
  exact h

theorem weighted_energy (hR : 1 ≤ R) (hnet : Gram.LooseNet W (3 * h) R ρ)
    (hh : 3 * R ^ 9 ≤ h) (hl : h ≤ H) (hp : (primes H).Nonempty)
    (hm : (mass (primes H))⁻¹ ≤ R) (hk : 0 < k)
    (hY : 64 * (h : ℝ) ≤ Y) (hq : 32 * (Erase.modulus (primes H) : ℝ) ≤ Y)
    (ha : InWindow Y 4 a) (hw : W.Aligned h k a) :
    ‖ip (primeError H) (Gram.product a a)‖ ≤ k ^ 2 * (3072 * (8 / R + 8 * ρ)) := by
  have he := prime_envelope hR hnet hh hl hp hm
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hr : 0 < h := by
    have : 0 < (h : ℝ) := lt_of_lt_of_le (by positivity) hh
    exact_mod_cast this
  have hunit := hw.scale (inv_nonneg.mpr hk.le)
  rw [inv_mul_cancel₀ hk.ne'] at hunit
  have hu := he.aligned hr (Erase.modulus_pos primes_prime) (by linarith) hY
    (Gram.product_window (ha.scale k⁻¹) _) (Gram.product_aligned hunit hunit)
  rw [scale_product, ip_real_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), inv_pow] at hu
  exact (inv_mul_le_iff₀ (by positivity : 0 < k ^ 2)).mp hu

/-- These bounds involve the external weight at H. The inner band P can be
chosen after the short length and the two lower centers are fixed. -/
structure ShortData (W : Waves) (H h : ℕ) (δ R ρ : ℝ) : Prop where
  delta : 0 < δ
  one : 1 ≤ R
  mesh_pos : 0 ≤ ρ
  mesh : Gram.LooseNet W (3 * h) R ρ
  length : 3 * R ^ 9 ≤ h
  le : h ≤ H
  nonempty : (primes H).Nonempty
  inverse : (mass (primes H))⁻¹ ≤ R
  cost : (2 * Real.exp (Real.sqrt (z δ))) ^ 2 * (3072 * (8 / R + 8 * ρ)) ≤ (δ / 200) ^ 2

theorem ShortData.bound (D : ShortData W H h δ R ρ) (hp : ∀ p ∈ P, p.Prime)
    (hne : P.Nonempty) (hs : ∀ p ∈ P, p * h ≤ H) (hX : H * Y ≤ X)
    (hY : 64 * (h : ℝ) ≤ Y) (hq : 32 * (Erase.modulus (primes H) : ℝ) ≤ Y) :
    ∀ {a : Word} {k : ℝ}, 1 ≤ k → k ≤ Real.exp (Real.sqrt (z δ)) →
      InWindow X 4 a → W.Aligned H k a → Supported (U P a) 256 →
      (ip (weighted H) (U P a)).re ≤ 10 * size (U P a) + δ / 24 := by
  intro a k hk hk' ha hc hu
  have hρ := D.mesh_pos
  have hr := D.one
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hh : 0 < h := by
    have : 0 < (h : ℝ) := lt_of_lt_of_le (by positivity) D.length
    exact_mod_cast this
  have hH := hh.trans_le D.le
  have hp' : ∀ p ∈ P, p ≤ H :=
    fun p h => (Nat.le_mul_of_pos_right p hh).trans (hs p h)
  obtain ⟨y, hy, hv⟩ := lowered_center hp' hH hX ha hu
  have hlow := hc.lower_two hH (fun p _ => weight_nonneg P p) (sum_weight hp hne)
    (fun p h => ⟨(hp p h).pos, hs p h⟩)
  rw [lowerAverage_band] at hlow
  have hk₀ := zero_lt_one.trans_le hk
  have he := weighted_energy D.one D.mesh D.length D.le D.nonempty D.inverse
    (show 0 < 2 * k by positivity) (hY.trans hy) (hq.trans hy) hv hlow
  refine weighted_norm D.delta hu D.nonempty (he.trans (le_trans ?_ D.cost))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hk' (by norm_num)) 2)
    (by positivity)

end Chowla.Wave
