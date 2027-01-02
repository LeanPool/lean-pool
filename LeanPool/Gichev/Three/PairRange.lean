/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.TurnChart
public import LeanPool.Gichev.Three.SeparateRays
public import LeanPool.Gichev.Three.PlaneSpectrum

/-!
# Possible indices for prescribed leading forms
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real InnerProductSpace

/-- Both leading terms are fixed in the original coordinates. -/
def PairRange (k l : ℕ) (C E : ℂ) (D : ℤ) :=
  ∃ u v, Leading u k C ∧ Leading v l E ∧ LocalDegree (couple u v) D

/-- The two prescribed homogeneous leading forms vanish on a common ray. -/
def SharedRay (k l : ℕ) (C E : ℂ) :=
  ∃ x, piece k C (phase x) = 0 ∧ piece l E (phase x) = 0

variable {k l : ℕ} {C E : ℂ} {D : ℤ} {x : ℝ} {a : ℝ}

lemma turn_range (hk : k > 0) (hl : l > 0) (ha : a ≠ 0) (x : ℝ)
    (h : PairRange k l C E D) :
    PairRange k l (a * (phase x ^ k * C)) (phase x ^ l * E) (orient a D) := by
  obtain ⟨u, v, hu, hv, hd⟩ := h
  have b := hv.transformed hl 1 x
  rw [Complex.ofReal_one, one_mul] at b
  exact ⟨_, _, hu.transformed hk a x, b, change_index hu.1 hv.1 hd ha x⟩

lemma fix_axis (hk : k > 0) (hl : l > 0) (ha : a ≠ 0)
    (hc : phase x ^ k * C = a) :
    PairRange k l C E D ↔ PairRange k l 1 (phase x ^ l * E) (orient a D) := by
  constructor
  · intro h
    have H := turn_range hk hl (inv_ne_zero ha) x h
    have o : orient a⁻¹ D = orient a D := by simp [orient]
    rwa [hc, Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast ha : (a : ℂ) ≠ 0), o] at H
  intro h
  have H := turn_range hk hl ha (-x) h
  have C' : (a : ℂ) * ((phase x)⁻¹ ^ k * 1) = C := by
    rw [mul_one, inv_pow, ←hc, mul_comm, ←mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (phase_nonzero _)), one_mul]
  have o : orient a (orient a D) = D := by unfold orient;split <;> simp
  rwa [phase_neg, C', inv_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (phase_nonzero _)), one_mul, o] at H

lemma real_on_ray (hc : C ≠ 0) (h : piece k C (phase x) = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ phase x ^ k * C = a := by
  have e : phase x ^ k * C = ((phase x ^ k * C).re : ℂ) :=
    Complex.ext rfl h
  refine ⟨_, fun he => ?_, e⟩
  rw [he, Complex.ofReal_zero] at e
  exact mul_ne_zero (pow_ne_zero _ (phase_nonzero _)) hc e

/-- All indices for two fixed harmonic initial forms with a common ray. -/
theorem shared_spectrum (hk : k > 0) (hl : l > 0) (hc : C ≠ 0) (he : E ≠ 0)
    (h : SharedRay k l C E) :
    PairRange k l C E D ↔ D = 0 ∨ D.natAbs ∣ k.gcd l := by
  obtain ⟨x, hx, hy⟩ := h
  obtain ⟨a, ha, e⟩ := real_on_ray hc hx
  obtain ⟨b, hb, f⟩ := real_on_ray he hy
  rw [fix_axis hk hl ha e, f]
  change Planar k l b (orient a D) ↔ _
  rw [planar_spectrum hk hl hb]
  unfold orient;split <;> simp

lemma first_ray (hk : k > 0) (C : ℂ) : ∃ x, piece k C (phase x) = 0 := by
  obtain ⟨b, u, _, e⟩ := piece_wave k C
  change ∀ x, piece k C (phase x) = b * rot k u x at e
  refine ⟨(π / 2 + u) / k, ?_⟩
  rw [e, rot, mul_div_cancel₀ _ (by positivity : (k : ℝ) ≠ 0), add_sub_cancel_right,
    cos_pi_div_two, mul_zero]

theorem separate_restriction (hk : k > 0) (hl : l > 0) (hc : C ≠ 0)
    (h : ¬SharedRay k l C E) (H : PairRange k l C E D) :
    D = 0 ∨ D.natAbs = k.gcd l := by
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
  obtain ⟨u, v, hu, hv, d⟩ := (fix_axis hk hl ha e).mp H
  have U := pure_abs hk hl sep (leading_loop hk hl sep hu hv d)
  unfold orient at U;split at U <;> simpa using U

/-- The entire spectrum if the orders are prescribed and the initial forms may vary. -/
theorem all_planar_indices (hk : k > 0) (hl : l > 0) :
    (∃ C E, C ≠ 0 ∧ E ≠ 0 ∧ PairRange k l C E D) ↔
      D = 0 ∨ D.natAbs ∣ k.gcd l := by
  constructor
  · rintro ⟨C, E, hc, he, h⟩
    by_cases b : SharedRay k l C E
    · exact (shared_spectrum hk hl hc he b).mp h
    exact (separate_restriction hk hl hc b h).imp id (fun e => dvd_of_eq e)
  intro h
  refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
  exact (shared_spectrum hk hl one_ne_zero one_ne_zero
    ⟨0, by simp [piece, phase], by simp [piece, phase]⟩).mpr h

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
