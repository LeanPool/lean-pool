/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/
module

-- Upstream MIT notice and permission terms: see LeanPool/Gieseking.lean.

public import LeanPool.Gieseking.LogSineIntegral
import LeanPool.Gieseking.Extremum
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The maximum of the Lobachevsky angle sum

The sum of Lobachevsky functions at three nonnegative angles summing to π
is bounded by Gieseking's constant. On acute angles this follows from concavity.
-/

@[expose] public section

open Set Real
open BibliotecaDoG (Cl2 Cl2_continua)
open SerieDoTres (G)
open IntegralDaCorda (lobachevsky lobachevsky_e_Clausen derivada_lobachevsky soma_de_Milnor_regular)

namespace MaximoDeMilnor

/-- Λ ≤ G/2 em [0, π]: é o pico do G, Cl₂ ≤ G, pela metade. -/
lemma lob_le (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) : lobachevsky θ ≤ G / 2 := by
  rw [lobachevsky_e_Clausen θ h0 h1]
  have := PicoDoG.pico_do_G (2 * θ)
  linarith

/-- Λ ≤ 0 em [π/2, π]: a Clausen é negativa na segunda meia-volta. -/
lemma lob_nonpos (θ : ℝ) (h0 : π / 2 ≤ θ) (h1 : θ ≤ π) : lobachevsky θ ≤ 0 := by
  have hpi := pi_pos
  rw [lobachevsky_e_Clausen θ (by linarith) h1]
  have := PicoDoG.outra_meia_volta (2 * θ) (by linarith) (by linarith)
  linarith

lemma lob_continua : ContinuousOn lobachevsky (Icc 0 π) := by
  have hc : Continuous fun θ : ℝ => Cl2 (2 * θ) / 2 := (Cl2_continua.comp (by fun_prop :
    Continuous fun θ : ℝ => 2 * θ)).div_const 2
  exact hc.continuousOn.congr fun θ hθ => lobachevsky_e_Clausen θ hθ.1 hθ.2

/-- **Λ é côncava em [0, π/2]**: a derivada, −ln(2·sen θ), desce. -/
lemma concava : ConcaveOn ℝ (Icc 0 (π / 2)) lobachevsky := by
  have hpi := pi_pos
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (lob_continua.mono (Icc_subset_Icc le_rfl (by linarith))) ?_ ?_
  · rw [interior_Icc]
    intro θ hθ
    exact (derivada_lobachevsky θ hθ.1 (by linarith [hθ.2])).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(derivada_lobachevsky x hx.1 (by linarith [hx.2])).deriv,
      (derivada_lobachevsky y hy.1 (by linarith [hy.2])).deriv]
    have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
    have hs : Real.sin x ≤ Real.sin y :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) hy.2.le hxy
    have := Real.log_le_log (by positivity) (by linarith : 2 * Real.sin x ≤ 2 * Real.sin y)
    linarith

/-- **A soma de Milnor nunca passa de G**: para α, β, γ ≥ 0 com α + β + γ = π, Λ(α) + Λ(β) + Λ(γ) ≤
G. -/
theorem milnor_nao_passa_de_G (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : α + β + γ =
  π) :
    lobachevsky α + lobachevsky β + lobachevsky γ ≤ G := by
  have hpi := pi_pos
  have hG := soma_de_Milnor_regular
  by_cases hagudo : α ≤ π / 2 ∧ β ≤ π / 2 ∧ γ ≤ π / 2
  · obtain ⟨ha, hb, hc⟩ := hagudo
    have hconc := concava.2
    have hmα : α ∈ Icc 0 (π / 2) := ⟨hα, ha⟩
    have hmβ : β ∈ Icc 0 (π / 2) := ⟨hβ, hb⟩
    have hmγ : γ ∈ Icc 0 (π / 2) := ⟨hγ, hc⟩
    have h1 := hconc hmα hmβ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by
      norm_num)
    have hm : (1 / 2 : ℝ) • α + (1 / 2 : ℝ) • β ∈ Icc 0 (π / 2) := by
      simp only [smul_eq_mul, mem_Icc]
      constructor <;> linarith
    have h2 := hconc hm hmγ (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by
      norm_num)
    have hpt : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • α + (1 / 2 : ℝ) • β) + (1 / 3 : ℝ) • γ = π / 3 := by
      simp only [smul_eq_mul]
      linarith
    rw [hpt] at h2
    simp only [smul_eq_mul] at h1 h2
    linarith
  · have hle := lob_le
    by_cases ha : π / 2 < α
    · have := lob_nonpos α ha.le (by linarith)
      have := hle β hβ (by linarith)
      have := hle γ hγ (by linarith)
      linarith
    · by_cases hb : π / 2 < β
      · have := lob_nonpos β hb.le (by linarith)
        have := hle α hα (by linarith)
        have := hle γ hγ (by linarith)
        linarith
      · have hc : π / 2 < γ := by
          by_contra hc
          exact hagudo ⟨not_lt.mp ha, not_lt.mp hb, not_lt.mp hc⟩
        have := lob_nonpos γ hc.le (by linarith)
        have := hle α hα (by linarith)
        have := hle β hβ (by linarith)
        linarith

/-- E o máximo é atingido no regular: Λ(π/3) + Λ(π/3) + Λ(π/3) = G. -/
theorem maximo_no_regular : lobachevsky (π / 3) + lobachevsky (π / 3) + lobachevsky (π / 3) = G :=
  by
  have := soma_de_Milnor_regular
  linarith

end MaximoDeMilnor
