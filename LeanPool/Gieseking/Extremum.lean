/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/
module

-- Upstream MIT notice and permission terms: see LeanPool/Gieseking.lean.

public import LeanPool.Gieseking.Dilogarithm
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extrema of the Clausen function

The Clausen sine series increases to its maximum at π/3 and then decreases to zero at π.
Odd symmetry and periodicity determine the global bounds.
-/

@[expose] public section

open Set
open scoped Real
open BibliotecaDoG (Cl2 Cl2_continua Cl2_zero Cl2_pi Cl2_neg Cl2_periodo G_e_Clausen)
open SerieDoTres (G)

namespace PicoDoG

/-! ## 1. A margem e o seu sinal -/

/-- Antes de 60°, a corda é menor que o raio, e a margem é positiva. -/
lemma margem_positiva (x : ℝ) (h0 : 0 < x) (h1 : x < π / 3) : 0 < -Real.log (2 * Real.sin (x / 2))
  := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs' : Real.sin (x / 2) < Real.sin (π / 6) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [Real.sin_pi_div_six] at hs'
  exact neg_pos.mpr (Real.log_neg (by linarith) (by linarith))

/-- De 60° a 180°, a corda é maior que o raio, e a margem é negativa. -/
lemma margem_negativa (x : ℝ) (h0 : π / 3 < x) (h1 : x < π) : -Real.log (2 * Real.sin (x / 2)) < 0
  := by
  have hpi := Real.pi_pos
  have hs' : Real.sin (π / 6) < Real.sin (x / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [Real.sin_pi_div_six] at hs'
  exact neg_lt_zero.mpr (Real.log_pos (by linarith))

/-! ## 2. Sobe, desce, e a outra meia volta -/

/-- De 0 a 60°, a Clausen sobe (estritamente). -/
theorem sobe : StrictMonoOn Cl2 (Icc 0 (π / 3)) := by
  have hpi := Real.pi_pos
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) Cl2_continua.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(margem x hx.1 (by linarith [hx.2])).deriv]
  exact margem_positiva x hx.1 hx.2

/-- De 60° a 180°, a Clausen desce (estritamente). -/
theorem desce : StrictAntiOn Cl2 (Icc (π / 3) π) := by
  have hpi := Real.pi_pos
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) Cl2_continua.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(margem x (by linarith [hx.1]) (by linarith [hx.2])).deriv]
  exact margem_negativa x hx.1 hx.2

/-- **O G é positivo**: a Clausen sobe de 0, em 0°, até o G, em 60°. -/
theorem G_positivo : 0 < G := by
  have hpi := Real.pi_pos
  have h := sobe ⟨le_refl 0, by positivity⟩ ⟨by positivity, le_refl _⟩ (by positivity : (0 : ℝ) <
    π / 3)
  rwa [Cl2_zero, G_e_Clausen] at h

/-- Na meia volta, de 0 a 180°, a Clausen fica entre 0 e o G. -/
theorem meia_volta (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) : 0 ≤ Cl2 θ ∧ Cl2 θ ≤ G := by
  have hpi := Real.pi_pos
  rw [← G_e_Clausen]
  rcases le_total θ (π / 3) with h | h
  · have ha := sobe.monotoneOn ⟨le_refl 0, by positivity⟩ ⟨h0, h⟩ h0
    have hb := sobe.monotoneOn ⟨h0, h⟩ ⟨by positivity, le_refl _⟩ h
    rw [Cl2_zero] at ha
    exact ⟨ha, hb⟩
  · have ha := desce.antitoneOn ⟨h, h1⟩ ⟨by linarith, le_refl π⟩ h1
    have hb := desce.antitoneOn ⟨le_refl _, by linarith⟩ ⟨h, h1⟩ h
    rw [Cl2_pi] at ha
    exact ⟨ha, hb⟩

/-- Na outra meia volta, de 180° a 360°, a Clausen é negativa: Cl₂(θ) = −Cl₂(2π − θ). -/
theorem outra_meia_volta (θ : ℝ) (h0 : π ≤ θ) (h1 : θ ≤ 2 * π) : Cl2 θ ≤ 0 := by
  have e : Cl2 θ = -Cl2 (2 * π - θ) := by
    rw [← Cl2_neg, ← Cl2_periodo (-(2 * π - θ))]
    congr 1
    ring
  have := (meia_volta (2 * π - θ) (by linarith) (by linarith)).1
  linarith

/-! ## 3. O pico e o vale -/

/-- Na volta inteira, de 0 a 360°, a Clausen não passa do G. -/
theorem volta (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) : Cl2 θ ≤ G := by
  rcases le_total θ π with h | h
  · exact (meia_volta θ h0 h).2
  · linarith [outra_meia_volta θ h h1, G_positivo]

/-- **O pico do G**: para todo θ, Cl₂(θ) ≤ G. -/
theorem pico_do_G (θ : ℝ) : Cl2 θ ≤ G := by
  have hpi := Real.pi_pos
  have h2 : 0 < 2 * π := by positivity
  have hper : Function.Periodic Cl2 (2 * π) := fun x => Cl2_periodo x
  have hn1 : ((⌊θ / (2 * π)⌋ : ℤ) : ℝ) ≤ θ / (2 * π) := Int.floor_le _
  have hn2 : θ / (2 * π) < ((⌊θ / (2 * π)⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2] at hn1
  rw [div_lt_iff₀ h2] at hn2
  rw [← hper.sub_int_mul_eq ⌊θ / (2 * π)⌋]
  exact volta _ (by linarith) (by linarith)

/-- O G é o máximo da Clausen, atingido em 60°. -/
theorem maximo_em_sessenta : IsMaxOn Cl2 univ (π / 3) :=
  isMaxOn_iff.mpr fun θ _ => by rw [G_e_Clausen]; exact pico_do_G θ

/-- **O vale**: −G ≤ Cl₂(θ) para todo θ (a simetria ímpar; o fundo é em 300°). -/
theorem vale_do_G (θ : ℝ) : -G ≤ Cl2 θ := by
  have := pico_do_G (-θ)
  rw [Cl2_neg] at this
  linarith

/-- **O pico é só em 60°**: numa volta, de 0 a 360°, Cl₂(θ) = G só em θ = π/3. -/
theorem pico_unico (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) (hG : Cl2 θ = G) : θ = π / 3 := by
  have hpi := Real.pi_pos
  have hGp : 0 < Cl2 (π / 3) := by rw [G_e_Clausen]; exact G_positivo
  rw [← G_e_Clausen] at hG
  rcases lt_trichotomy θ (π / 3) with h | h | h
  · have := sobe ⟨h0, h.le⟩ ⟨by positivity, le_refl _⟩ h
    linarith
  · exact h
  · rcases le_total θ π with h' | h'
    · have := desce ⟨le_refl _, by linarith⟩ ⟨h.le, h'⟩ h
      linarith
    · have := outra_meia_volta θ h' h1
      linarith

end PicoDoG
