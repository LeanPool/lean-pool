/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Initial short dictionary from divisor choices

The tolerance η controls the mass lost by truncation. The exponent c is
independent of η and of the precision of the later fit. The ordinary law
uses mass 1/X on each integer, so the unnormalized block error carries QH.
-/

@[expose] public section
open Filter Real Finset Chowla.Divisors Chowla.Law
noncomputable section
namespace Chowla.Sample

/-- The divisor estimate needed at a fixed exterior list. -/
def Supply : Prop :=
  ∀ (J : Finset ℚ) (D : ℕ), Clears J D → 0 < D →
    ∃ β : ℝ, 0 < β ∧ ∀ γ : ℝ, 0 < γ → γ < β → ∀ η : ℝ, 0 < η →
      ∀ᶠ Q : ℕ in atTop, ∃ A : Finset ℕ,
        (∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) ∧ (∀ d ∈ A, D ∣ d) ∧
        0 < mass A ∧ log (1 / mass A) ≤ allowance Q ∧
        (∀ u b, discarded u b A D J (growth (β - γ) Q) (growth (β + γ) Q) ≤
          η * b * Q * mass A) ∧
        (∀ u b, I u b (fun _ n => w A n / mass A -
          W A (growth (β - γ) Q) (growth (β + γ) Q) n) ≤ η * b)

/-- The contents of an initial dictionary certificate at one scale. -/
def Initial (u : Cut) (b : ℕ) (ε c η : ℝ) (Q : ℕ) : Prop :=
  ∃ (A : Finset ℕ) (U V : ℝ) (book : Finset (Fin (Q ^ 2) → ℝ))
      (a : ℕ → ℕ → Fin (Q ^ 2) → ℝ),
    0 < Q ∧ (∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) ∧ 0 < mass A ∧ 0 < U ∧ 0 < V ∧
    1 ≤ V / mass A ∧ log (V / mass A) ≤ 2 * allowance Q ∧
    (∀ u' b', I u' b' (fun _ n => w A n / mass A - W A U V n) ≤ η * b') ∧
    (∀ X n, a X n ∈ book) ∧ (∀ v ∈ book, ∀ i, |v i| ≤ 1) ∧
    log (2 * (book.card : ℝ)) ≤ (Q : ℝ) ^ 2 / (V / mass A) * growth (-c) Q ∧
    ∀ {f : Obs} {δ : ℝ} {B : ℕ}, Fit u B f δ → 2 * Q * b ≤ B →
      risk u (Q * b) (Q ^ 2) f (fun n => W A U V n) a ≤
        (16 * δ + ε) * Q * (Q : ℝ) ^ 2

/-- The first saving in the number of words, with the entire second half of
the sampling argument uniform in the discarded-mass tolerance. -/
theorem initial_of_supply (hs : Supply) (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∀ᶠ Q : ℕ in atTop, Initial u b ε c η Q := by
  obtain ⟨g, J, r, D, hg, hp, hJ, hk, hD, hc⟩ := exists_fixed u b hε
  obtain ⟨β, hβ, ha⟩ := hs J D hc hD
  obtain ⟨γ, τ, c, hγ, hγ', hτ, hc', hsize, herror⟩ := exponents hβ (card_pos.mpr hk)
  refine ⟨c, hc', ?_⟩
  intro η hη
  let ξ := min η (tolerance ε b)
  have hξ : 0 < ξ := lt_min hη (tolerance_pos hε b)
  filter_upwards [ha γ hγ hγ' ξ hξ, sites_eventually J, eventually_ge_atTop 2,
    mask_eventually hτ, cap_eventually (add_pos hβ hγ),
    budget_eventually r D hc' hsize,
    accuracy_eventually J.card b (half_pos hε) herror] with Q hA hsites hQ hθ hcap hbook herr
  obtain ⟨A, hr, hd, hm, hM, hbad, hlost⟩ := hA
  have h : Setup A D J Q (Q ^ 2) :=
    ⟨by omega, by nlinarith, hD, hJ, hk, hr, hd, hm, hc, fun d had => hsites d (hr d had).2⟩
  obtain ⟨hV, hB⟩ := hcap A D J _ h hM
  obtain ⟨book, a, hmemb, hw, hnum, hrisk⟩ := finite_start h hg hp
    (growth_pos (β - γ) Q) (growth_pos _ _) hθ (growth (β + γ) Q)
  refine ⟨A, growth (β - γ) Q, growth (β + γ) Q, book, a, h.hQ, hr, hm, growth_pos ..,
    growth_pos .., hV, hB, ?_, hmemb, hw, hbook A book.card hm hB
      (card_pos.mpr ⟨_, hmemb 0 0⟩) hnum, ?_⟩
  · intro u' b'
    exact (hlost u' b').trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))
  · intro f δ B hf hB'
    have he : discarded u b A D J (growth (β - γ) Q) (growth (β + γ) Q) ≤
        tolerance ε b * b * Q * mass A :=
      (hbad u b).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right ..)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hm.le)
    rw [← Nat.cast_pow]
    exact (hrisk hf hB').trans (finish_numeric (H := Q ^ 2) hε hf.nonneg hm herr he)

end Chowla.Sample
