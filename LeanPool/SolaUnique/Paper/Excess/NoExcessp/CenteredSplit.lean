/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centerlem
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # No Excessp: Centered Split -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `no-excessp#centered-split`. Unshifted centering for a field
vanishing at zero, with constants uniform in the dimension, domain and field. -/
theorem no_excessp.centered_split (p : ℝ) (hp : 2 < p) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) :
    ∃ ν₁ Λ₁ C_P : ℝ, 0 < ν₁ ∧ ν₁ ≤ 1 ∧ 1 ≤ Λ₁ ∧ 1 ≤ C_P ∧
      ∀ {n : ℕ} (hpn : p < n) (Ω : TopologicalSpace.Opens (Fin n → ℝ)),
        Bornology.IsBounded (Ω : Set (Fin n → ℝ)) → IsConnected (Ω : Set (Fin n → ℝ)) →
        IsLipschitzDomain (Ω : Set (Fin n → ℝ)) →
      ∀ a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
        IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
        (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0) →
      ∃ b P : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
        SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b ∧ IsCaratheodory Ω P ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
          (∀ z, a x z = b x z + P x z ∧ len (P x z) ≤ C_P) ∧ P x 0 = 0 := by
  obtain ⟨v, L, C, hv, hv', hL, hC, _, _, _, _, h⟩ := centerlem p hp ν Λ hν hνΛ
  refine ⟨v, L, C, hv, hv', hL, hC, ?_⟩
  intro n hpn Ω hΩb hΩc hΩL a ha hg h0
  obtain ⟨b, P, hb, -, -⟩ := h hpn Ω hΩb hΩc hΩL a ha hg (fun _ => 1)
    aemeasurable_const (fun _ _ => le_rfl)
  obtain ⟨hbc, hPc, he⟩ := hb (fun _ => 0) aemeasurable_const (fun _ _ => by simp [len_zero])
  simp only [zero_add, Real.one_rpow, mul_one] at he
  refine ⟨_, _, ⟨hbc, hv, hv', hL, ?_⟩, hPc, ?_⟩
  · filter_upwards [he] with x hx z y w
    exact ⟨(hx z y w).2.1, (hx z y w).2.2.1⟩
  · filter_upwards [he, h0] with x hx hx0
    refine ⟨fun z => ⟨(hx z 0 0).1, (hx z 0 0).2.2.2⟩, ?_⟩
    have hz := (hx 0 0 0).2.1
    rw [len_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero] at hz
    have hb0 := norm_le_zero_iff.mp ((norm_le_len _).trans hz)
    simpa only [hx0, hb0, zero_add] using (hx 0 0 0).1.symm

end PLaplace.Paper

end
