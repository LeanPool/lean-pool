/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.GeometryThreshold
public import LeanPool.OrdinaryChowla.CentralLift.Polynomial

/-!
# The geometric assertion in normalized coordinates

All hypotheses are on the original balanced graph and explicit
polynomial comparisons. The coefficient corrections, successive
lifts and final rational approximants are constructed internally.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla ErdosGRH

universe u v

theorem eventually_normalized_geometry (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∃ (C : ℕ) (c : ℝ), 1 ≤ C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq ι]
      (B : Bracket α) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (W : α → ℝ) (Q h D K T : ℝ) (E : Edges ι),
      Fintype.card α = r →
      Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y → Q ^ 20 ≤ h → h ≤ Y →
      2 ≤ T → T ≤ ((dyadicPrimes Q).card : ℝ) ^ c →
      1 ≤ K → K ≤ T → B.Bounded D → D ≤ T → (∀ t, |W t| ≤ Y ^ b) →
      Positions E X (dyadicPrimes Q) Y Q → Balanced E →
      Y * ((dyadicPrimes Q).card : ℝ) ^ 2 ≤ T * countEdges E univ univ →
      (∀ i, HorizontalControl W N (sampleDegree N b) K h Y (X i) (v i)) →
      (∀ ⦃i j p q⦄, (p, q) ∈ E i j → ∃ c A,
        Nonempty (PolynomialEdge B N (v i) (v j) (z i) (z j) p q c A K (h * X i / q) (h / Q))) →
      LocalForm N h X v (T ^ C) ∧ max 1 (Poly.interpolation N * T ^ C) < h := by
  classical
  obtain ⟨A, hA, ha⟩ := CentralLift.Charts.polynomial_inputs.{v, u} r N
  obtain ⟨L, hL⟩ := local_form_bound.{u, v} r N b
  let C := A * (L + 1)
  have hac : A ≤ C := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hc : 1 ≤ C := by omega
  refine ⟨C, geometryCut r C, hc, geometryCut_pos r hc, ?_⟩
  filter_upwards [eventually_concrete_geometry.{u, v} hGRH r N b hb,
    eventually_scale hGRH, Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (Poly.interpolation N))] with Y hg hs hi
  intro α ι _ _ _ B X v z W Q h D K T E hr hQ₁ hQ₂ hh hh' ht hT hK hk hB hD hW
    hp hsym hm hv he
  have hs := hs Q hQ₁ hQ₂
  have hh₁ : Q ≤ h := (le_self_pow₀ hp.hQ (show 20 ≠ 0 by decide)).trans hh
  have h₀ := hp.qpos.trans_le hh₁
  let G := initialCharts N v z hp hB h₀
  let _ := nonempty_positions hp hs.npos hm
  have htc := geometryCut_power hs hc ht hT
  obtain ⟨h₁, h₂, h₃⟩ := power_inputs hs hc hb ht htc
  have ht₁ : 1 ≤ T := by linarith
  have hta : T ≤ T ^ A := le_self_pow₀ ht₁ (by omega)
  have hAc := pow_le_pow_right₀ ht₁ hac
  have hK₀ := zero_le_one.trans hK
  specialize ha G E K T Y hr rfl ht hK₀ hk hD hs (hAc.trans h₁) hh hp hm
  obtain ⟨hd, hd', hj, hl, hm', hlong, hload, hheight, hacc⟩ := ha
  have hG : G.Input K E := he
  refine ⟨?_, output_radius hs N (hi.trans hs.log_q) hh htc⟩
  by_contra hn
  have hex := local_or_excludes (hheight.trans hAc) (hacc.trans hAc) hn
  obtain ⟨V, hV⟩ := hg G W _ K E hr rfl rfl rfl hQ₁ hQ₂ hd hd' hj hl hp hsym hm'
    hh₁ hh' hK (hk.trans h₂) (hD.trans h₃) hW hG hlong hload hex hv
  have hform := hL D K h _ Y (T ^ A) X v V (ht.trans hta) hB.nonneg (hD.trans hta) hK₀
    (hk.trans hta) hd hd' (inv_inv _).le hp.ypos hV
  apply hn
  apply hform.mono
  rw [← pow_mul]
  exact pow_le_pow_right₀ ht₁ (Nat.mul_le_mul_left A (Nat.le_succ _))

end Chowla.PrimeTwist.Spectrum
