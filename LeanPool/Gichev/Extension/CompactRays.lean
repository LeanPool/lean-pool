/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import LeanPool.Gichev.Extension.Isolated
public import LeanPool.Gichev.Arcs.SharpSphere
public import LeanPool.Gichev.Three.FixedForms

/-!
# Finiteness of ray intersections on the sphere
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
namespace AngularMode
open MvPolynomial Angular.Cartesian
open Angular (Coeff mode wave q base base_endpoint radialPart)
open scoped ContDiff
variable {k l n i : ℕ} {D : ℤ} {B : ℝ} {x r : ℝ}

theorem finite_on {u : ℝ → ℝ} (h : ContDiff ℝ ω u) (nz : ∃ t, u t ≠ 0) (a b : ℝ) :
    {x | x ∈ Set.Icc a b ∧ u x = 0}.Finite := by
  have ha : AnalyticOnNhd ℝ u Set.univ := h.analyticOnNhd
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with e|e
  · obtain ⟨t, nt⟩ := nz
    exact (nt (e (Set.mem_univ t))).elim
  have h' : {x | u x ≠ 0} ∈ codiscreteWithin (Set.Icc a b) :=
    codiscreteWithin_mono (Set.subset_univ _) e
  exact (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin h').subset
    (fun x hx => ⟨hx.1, fun n => n hx.2⟩)

theorem angle_bounded (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) (2 * π), cos t = x ∧ sin t = y := by
  obtain ⟨θ, hc, hs⟩ := angle_unit x y h
  let j : ℤ := ⌊θ / (2 * π)⌋
  let t := 2 * π * Int.fract (θ / (2 * π))
  have e : θ = t + j * (2 * π) := by
    change θ = 2 * π * (θ / (2 * π) - j) + j * (2 * π)
    rw [mul_sub, mul_div_cancel₀ _ two_pi_pos.ne'];ring
  have he : t ∈ Set.Icc (0 : ℝ) (2 * π) := ⟨mul_nonneg two_pi_pos.le (Int.fract_nonneg _),
    (mul_le_mul_of_nonneg_left (Int.fract_lt_one _).le two_pi_pos.le).trans (mul_one _).le⟩
  rw [e, cos_add_int_mul_two_pi] at hc
  rw [e, sin_add_int_mul_two_pi] at hs
  exact ⟨t, he, hc, hs⟩

theorem on_globe {z : Fin 3 → ℝ} (h : Conic.unit z) :
    ∃ s ∈ Set.Icc (0 : ℝ) π, ∃ t ∈ Set.Icc (0 : ℝ) (2 * π), z = polarPoint s t := by
  unfold Conic.unit at h
  let s := arccos (z 2)
  have he : cos s = z 2 := cos_arccos (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)])
    (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)])
  have h' : z 0 ^ 2 + z 1 ^ 2 = sin s ^2 := by nlinarith [sin_sq_add_cos_sq s, congrArg (·^2) he]
  refine ⟨s, ⟨arccos_nonneg _, arccos_le_pi _⟩, ?_⟩
  by_cases hn : sin s = 0
  · rw [hn] at h'
    have h₀ : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have h₁ : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    refine ⟨0, ⟨le_rfl, two_pi_pos.le⟩, ?_⟩
    funext j; fin_cases j <;> simp [polarPoint, he, hn, h₀, h₁]
  obtain ⟨t, ht, c, d⟩ := angle_bounded (z 0 / sin s) (z 1 / sin s)
    (by rw [div_pow, div_pow, ←add_div, h', div_self (pow_ne_zero _ hn)])
  refine ⟨t, ht, ?_⟩
  funext j; fin_cases j <;> simp [polarPoint, he, c, d, mul_div_cancel₀ _ hn]

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
