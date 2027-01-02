/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.UniformIndices
public import LeanPool.Gichev.Extension.SphericalTurn
public import LeanPool.Gichev.Extension.RotateIndex

/-!
# Realization of the full index spectrum in large fixed degrees
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
namespace AngularMode
open MvPolynomial Angular.Cartesian
open Angular (Coeff mode wave q base base_endpoint radialPart)
open scoped ContDiff
variable {k l n i : ℕ} {D : ℤ} {B : ℝ} {M : Data} {x r : ℝ}

variable {a : ℝ} {C E : ℂ}

lemma turn_occurs (ha : a ≠ 0) (x : ℝ) (h : Occurs n k l C E D) :
    Occurs n k l (a * (phase x ^ k * C)) (phase x ^ l * E) (orient a D) := by
  obtain ⟨f, g, hf, hg, zf, zg, u, v, fin, idx⟩ := h
  obtain ⟨f', hf', zf', u'⟩ := swing a x hf zf
  obtain ⟨g', hg', zg', ev⟩ := swing 1 x hg zg
  have v' : ∀ s t, eval (polarPoint s t) g' = eval (polarPoint s (t + x)) g :=
    fun s t => (ev s t).trans (one_mul _)
  refine ⟨f', g', hf', hg', zf', zg', ?_, ?_, roll_finite x a ha u' v' fin,
    roll_degree x a ha hf zf hg zg u' v' idx⟩
  · intro s t
    rw [u', u]; unfold piece
    rw [phase_add, mul_pow, show phase t ^ k * ((a : ℂ) * (phase x ^ k * C)) =
        (a : ℂ) * ((phase t ^ k *phase x ^ k) * C) by ring,
          Complex.mul_im (a : ℂ), Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  · intro t
    simp_rw [v']
    have eq : piece l (phase x ^ l * E) (phase t) = piece l E (phase (t + x)) := by
      rw [piece, piece, phase_add, mul_pow, mul_assoc]
    rw [eq]
    exact v (t + x)

lemma pole_axis (ha : a ≠ 0)
    (hc : phase x ^ k * C = a) :
    Occurs n k l C E D ↔ Occurs n k l 1 (phase x ^ l * E) (orient a D) := by
  constructor
  · intro h
    have H := turn_occurs (inv_ne_zero ha) x h
    have o : orient a⁻¹ D = orient a D := by simp [orient]
    rwa [hc, Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast ha : (a : ℂ) ≠ 0), o] at H
  intro h
  have H := turn_occurs ha (-x) h
  have C' : (a : ℂ) * ((phase x)⁻¹ ^ k * 1) = C := by
    rw [mul_one, inv_pow, ←hc, mul_comm, ←mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (phase_nonzero _)), one_mul]
  have o : orient a (orient a D) = D := by unfold orient;split <;> simp
  rwa [phase_neg, C', inv_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (phase_nonzero _)), one_mul, o] at H

/-- A single bound on the degree works for the entire index spectrum. -/
theorem mode_spectrum (hk : k > 0) (hl : l > 0) (hc : C ≠ 0) (he : E ≠ 0) :
    ∀ᶠ n in atTop, ∀ D : ℤ, Occurs n k l C E D ↔ PairRange k l C E D := by
  by_cases h : SharedRay k l C E
  · obtain ⟨x, hx, hy⟩ := h
    obtain ⟨a, ha, e⟩ := real_on_ray hc hx
    obtain ⟨b, hb, f⟩ := real_on_ray he hy
    filter_upwards [shared_all hk hl hb] with n H D
    rw [pole_axis ha e, fix_axis hk hl ha e, f]
    exact H _
  obtain ⟨x, hx⟩ := first_ray hk C
  obtain ⟨a, ha, e⟩ := real_on_ray hc hx
  have sep : Separate k l (phase x ^ l * E) := by
    intro t ht hj
    apply h
    refine ⟨t + x, ?_, ?_⟩
    · rw [piece, phase_add, mul_pow, mul_assoc, e]
      change piece k a (phase t) = 0
      rw [piece_real, ht, mul_zero]
    rw [piece, phase_add, mul_pow, mul_assoc]
    exact hj
  filter_upwards [separate_all hk hl sep] with n H D
  rw [pole_axis ha e, fix_axis hk hl ha e]
  exact H _

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
