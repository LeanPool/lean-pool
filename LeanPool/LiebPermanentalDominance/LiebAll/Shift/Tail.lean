/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Radial

/-! # Step functions with nonnegative radial moments

A suffix bound on the first moment suffices for every higher power.
For a negative bin use the upper endpoint for that power, including
on the suffix. For a positive bin use the lower endpoint.
-/

public section
namespace Lieb.Shift
open MeasureTheory Real Set

variable {a b d M T : ℝ} {f : ℝ → ℝ} {P : ℝ → ℝ → Prop}

/-- Existence of a controlled tail function satisfying the pointwise property and the required
moment bounds. -/
@[expose] def Tail (P : ℝ → ℝ → Prop) (a M T : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Controlled f ∧ (∀ r, a ≤ r → P r (f r)) ∧
    M ≤ moment f 0 a ∧ ∀ k : ℕ, a^k*T ≤ moment f (k+1) a

theorem Tail.zero (hp : ∀ r, a ≤ r → P r 0) : Tail P a 0 0 := by
  refine ⟨fun _ => 0, ⟨measurable_const, 0, fun _ _ => by simp⟩, hp, ?_, ?_⟩ <;>
    simp [moment]

/-- Extends a tail function by a constant up to the chosen cutoff. -/
@[expose] noncomputable def prepend (b d : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if x ≤ b then d else f x

theorem Controlled.prepend (hf : Controlled f) (b d : ℝ) : Controlled (Shift.prepend b d f) := by
  obtain ⟨hm,C,hc⟩ := hf
  exact ⟨Measurable.ite measurableSet_Iic measurable_const hm, max ‖d‖ C, fun x hx => by
    unfold Shift.prepend
    split
    · exact le_max_left _ _
    · exact le_max_of_le_right (hc x hx)⟩

theorem moment_prepend (ha : 0 ≤ a) (hab : a ≤ b) (hf : Controlled f) (d : ℝ) (k : ℕ) :
    moment (prepend b d f) k a =
      (∫ x in Ioc a b, x^k * exp (-x) * d) + moment f k b := by
  unfold moment
  rw [split_tail hab ((hf.prepend b d).integ ha k)]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioc (fun x hx => by rw [prepend, ite_eq_left hx.2])
  · exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => by
      rw [prepend, ite_eq_right (not_le.mpr hx)])

theorem higher_bin (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) {r : ℝ}
    (hr : ∀ x ∈ Ioc a b, r ^ k * d ≤ x ^ k * d) :
    r^k * (d * ((1+a)*exp (-a) - (1+b)*exp (-b))) ≤
      ∫ x in Ioc a b, x^(k+1) * exp (-x) * d := by
  rw [← first_weight ha hab, ← mul_assoc, ← integral_const_mul]
  have hi (j : ℕ) := (Scalar.gamma_integrable j).mono_set
    (show Ioc a b ⊆ Ioi 0 from Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))
  have hi' : IntegrableOn (fun x => x * exp (-x)) (Ioc a b) := by simpa using hi 1
  refine setIntegral_mono_on (hi'.const_mul _) ((hi _).mul_const _) measurableSet_Ioc ?_
  intro x hx
  have hx' := ha.trans hx.1.le
  refine (mul_le_mul_of_nonneg_right (hr x hx) (show 0 ≤ x*exp (-x) by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

theorem Tail.step (hf : Tail P b M T) (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : ∀ r, a ≤ r → r ≤ b → P r d) (ht : 0 ≤ T) {M' T' : ℝ} (ht' : 0 ≤ T')
    (h₀ : M' ≤ d * (exp (-a) - exp (-b)) + M)
    (h₁ : T' ≤ d * ((1 + a) * exp (-a) - (1 + b) * exp (-b)) + T) :
    Tail P a M' T' := by
  obtain ⟨f,hf,hp',hm,hk⟩ := hf
  refine ⟨prepend b d f, hf.prepend b d, fun r hr => ?_, ?_, fun k => ?_⟩
  · unfold prepend
    split
    · exact hp r hr ‹_›
    · exact hp' r (le_of_not_ge ‹_›)
  · rw [moment_prepend ha hab hf, integral_mul_const]
    simp only [pow_zero, one_mul, zero_weight ha hab]
    exact h₀.trans (add_le_add (mul_comm _ _).le hm)
  · rw [moment_prepend ha hab hf]
    rcases le_total 0 d with hd|hd
    · refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg ha k)).trans ?_
      rw [mul_add]
      exact add_le_add (higher_bin ha hab k (fun x hx =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hx.1.le _) hd))
        ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab _) ht).trans (hk k))
    · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab k) ht').trans
        ((mul_le_mul_of_nonneg_left h₁ (pow_nonneg (ha.trans hab) k)).trans ?_)
      rw [mul_add]
      exact add_le_add (higher_bin ha hab k (fun x hx =>
        mul_le_mul_of_nonpos_right (pow_le_pow_left₀ (ha.trans hx.1.le) hx.2 _) hd)) (hk k)

theorem Tail.finish (hf : Tail P 0 M T) (hm : 0 ≤ M) (ht : 0 ≤ T) :
    ∃ f : ℝ → ℝ, Controlled f ∧ (∀ r, 0 ≤ r → P r (f r)) ∧ Gaussian.Radial f := by
  obtain ⟨f,hf,hp,hm',hk⟩ := hf
  refine ⟨f,hf,hp,hf.radial ?_⟩
  rintro (_|k)
  · exact hm.trans hm'
  · exact (mul_nonneg (pow_nonneg le_rfl _) ht).trans (hk k)

end Lieb.Shift
