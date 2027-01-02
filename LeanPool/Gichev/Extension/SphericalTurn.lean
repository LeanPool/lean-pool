/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.WholeSphere

/-!
# Rotations of finite angular expansions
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

variable {a : ℝ} {f g f' g' : Form}

/-- Rotate all angular profiles by the same angle and multiply them by a common scalar. -/
def swivel (a x : ℝ) (M : Data) : Data := fun j t => a * M j (t + x)
lemma spin_band (a x : ℝ) (H : Band n M) : Band n (swivel a x M) := by
  refine ⟨?_, fun t => by simp [swivel, H.start], fun j hj t => by simp [swivel, H.stop j hj]⟩
  intro j
  obtain ⟨b, u, p, e⟩ := H.waves j
  rcases le_total 0 a with h|h
  · refine ⟨a * b, u - j * x, mul_nonneg h p, fun t => ?_⟩
    rw [swivel, e, rot, rot, show (j : ℝ) * (t + x) - u = j * t - (u - j * x) by ring, mul_assoc]
  refine ⟨-a * b, (u - j * x) + π, mul_nonneg (neg_nonneg.mpr h) p, fun t => ?_⟩
  rw [swivel, e, rot, rot, show (j : ℝ) * t - (u - j * x + π) = j * (t + x) - u - π by ring,
    cos_sub_pi]
  ring

lemma swing (a x : ℝ) (hf : Harmonic n f) (zf : onChart f 0 = 0) :
    ∃ f' : Form, Harmonic n f' ∧ onChart f' 0 = 0 ∧
      ∀ s t, eval (polarPoint s t) f' = a * eval (polarPoint s (t + x)) f := by
  obtain ⟨M, h, u⟩ := all_forms hf zf
  obtain ⟨f', hf', zf', u'⟩ := exists_form (spin_band a x h)
  refine ⟨_, hf', zf', fun s t => ?_⟩
  rw [u', u, series, series, mul_sum]
  exact sum_congr rfl fun j _ => by rw [swivel];ring

lemma roll_finite (x a : ℝ) (ha : a ≠ 0)
    (u : ∀ s t, eval (polarPoint s t) f' = a * eval (polarPoint s (t + x)) f)
    (v : ∀ s t, eval (polarPoint s t) g' = eval (polarPoint s (t + x)) g)
    (fin : (Conic.zeroSet f g).Finite) : (Conic.zeroSet f' g').Finite := by
  let L (z : Fin 3 → ℝ) := ![z 0 * cos x + z 1 * sin x, z 1 * cos x - z 0 * sin x, z 2]
  apply (fin.image L).subset
  rintro z ⟨hz, hf, hg⟩
  obtain ⟨s, _, t, _, rfl⟩ := on_globe hz
  rw [u] at hf; rw [v] at hg
  refine ⟨polarPoint s (t + x), ⟨?_, (mul_eq_zero.mp hf).resolve_left ha, hg⟩, ?_⟩
  · simp [Conic.unit, polarPoint, mul_pow, ←mul_add, cos_sq_add_sin_sq, sin_sq_add_cos_sq]
  funext j
  fin_cases j <;> simp [L, polarPoint, sin_add, cos_add]
  · linear_combination sin s * cos t * sin_sq_add_cos_sq x
  · linear_combination sin s * sin t * sin_sq_add_cos_sq x

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
