/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Geometry
public import LeanPool.OrdinaryChowla.CentralLift.Budget

/-!
# The obstruction for the original polynomial comparisons

The comparison used by the central lift truncates an integer polynomial
above the fixed degree. The same polynomial can then be used at the
terminal stage, since truncation does not change its evaluation.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla ErdosGRH

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  {G : CentralLift.Charts ι α} {E : Edges ι} {Y K : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem polynomial_truncate {x y : ι} {p q : ℕ} {c : α → ℤ} {A : ℕ → ℤ}
    (e : G.Original x y p q K c A) :
    Nonempty (G.Original x y p q K c (CentralLift.truncate G.d A)) := by
  refine ⟨⟨e.e, e.g, e.edeg, e.gdeg, e.esmall, e.gsmall, e.horizontal, ?_⟩⟩
  intro t
  rw [CentralLift.eval_truncate]
  exact e.central t

omit [Fintype ι] [DecidableEq ι] in
theorem input_original (e : G.Input K E) (hl : G.Long (G.limit K)) (hK : 0 ≤ K)
    (hp : Positions E G.X G.P Y G.Q) :
    OriginalEdges (G.setup K hl) G.B K G.h G.v G.z E := by
  intro i j p q hpq
  obtain ⟨c, A, ⟨he⟩⟩ := e hpq
  exact ⟨c, _, polynomial_truncate he,
    CentralLift.Charts.compare_input hK (hp.labels hpq).1 (hp.labels hpq).2 (hp.loc hpq) he⟩

universe u v

/-- The simultaneous integral form on an inverse-polynomial fraction
of vertices after excluding small local obstructions. -/
theorem eventually_concrete_geometry (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (G : CentralLift.Charts ι α) (W : α → ℝ) (d K : ℝ) (E : Edges ι),
      Fintype.card α = r → G.d = N → G.P = dyadicPrimes G.Q → G.pos.φ = 0 →
      Real.log Y ^ 1000000 ≤ G.Q → G.Q ^ 3 ≤ Y →
      0 < d → d ≤ 1 → (1 + G.colors K : ℝ) * d ≤ 1 →
      G.pos.N ^ (-densityGap) ≤ 8 * d →
      Positions E G.X G.P Y G.Q → Balanced E →
      8 * d * (Fintype.card ι : ℝ) * G.pos.N ^ 2 ≤ countEdges E univ univ →
      G.Q ≤ G.h → G.h ≤ Y → 1 ≤ K → K ≤ Y ^ smallLoss r →
      G.D ≤ Y ^ b → (∀ t, |W t| ≤ Y ^ b) →
      G.Input K E → G.Long (G.limit K) → (G.load K : ℝ) ≤ G.pos.N ^ ((4 : ℝ) / 100) →
      G.Excludes K → (∀ i, HorizontalControl W N (sampleDegree N b) K G.h Y (G.X i) (G.v i)) →
      ∃ V : Finset ι, geometryConclusion r N b G.D K G.h d Y G.X G.v V := by
  have he : ∀ᶠ n : ℝ in atTop, 2 ≤ n ^ ((3 : ℝ) / 10000) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10000)).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_geometry.{u, v} hGRH r N b hb,
    eventually_scale hGRH, eventually_counts hGRH he] with Y hg hs hn
  intro α ι _ _ _ _ G W d K E hr hN hP hz hQ₁ hQ₂ hd hd' hj hl hp hsym hm
    hh hh' hK hk hD hW hi hlong hload hex hv
  have h₁ := hs G.Q hQ₁ hQ₂
  have h₂ := hn G.Q hQ₁ hQ₂
  rw [← hP] at h₁ h₂
  obtain ⟨S, hS⟩ := CentralLift.Charts.fits hlong
    (by change (1 : ℝ) ≤ G.P.card; linarith [h₁.n16]) h₂ hload hex
  have hK₀ := zero_le_one.trans hK
  exact hg (G.setup K hlong) S G.B W G.v G.z d G.D K G.h E hr hN hP hQ₁ hQ₂ hS
    hd hd' hj hl (hi.respects hlong hK₀ hp hz) hp hsym hm hh hh' hK hk G.hB hD hW
    (input_original hi hlong hK₀ hp) hv

end Chowla.PrimeTwist.Spectrum
