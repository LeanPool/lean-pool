/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Limit
import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Regular
import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Step
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Regime
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Kernel
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Tail
import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Estimates
import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Lipschitz
import LeanPool.FPPFluctuations.Lattice.ScBalLimit.Weighted

/-! The two-offer derivative balance for planar subsequential limits (pl:1115–1163). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)

/-- (u:zero) (pl:1115–1117, 1122–1163): at almost every center the limit is a.s. differentiable and
`E[(P₁ + P₂)(M₀ + 1 − P₁)] = 0`, `P₁ = −∂_a U_∞`, `P₂ = −∂_b U_∞`. -/
theorem upper_zero_identity (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (hσ : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.val (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j)))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / ((1 + σ * ((y j : ℝ) / n j)) * n j)) atTop (𝓝 h))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => σ = 0 ∧ 0 < δ ∧ 4 * δ < d)
    (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (hU : ∀ j, Measurable (U j))
    (hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
      upperPenalized μ σ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0 (N j)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
          (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
          (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 1)
        ω (z 0) (z 1) = (U j ω z : EReal))
    (Λ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ))
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
    (Config 1))
      (U j)) atTop (𝓝 Λ))
    (M₀ : ℝ) (hM₀ : 1 ≤ M₀)
    (hφ : ∀ j (i : Fin 2) (s : ℝ), |deriv (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n
    j) ((y j : ℝ) / n j)) (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A j
    * x j) (n j) ((y j : ℝ) / n j))) i) s| ≤ M₀) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      (∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
      DifferentiableAt ℝ (⇑f) z) ∧
      ∫ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)), (-(fderiv ℝ (⇑f) z (EuclideanSpace.single 0 1)) -
      fderiv ℝ (⇑f) z (EuclideanSpace.single 1 1)) *
          (M₀ + 1 + fderiv ℝ (⇑f) z (EuclideanSpace.single 0 1)) ∂(Λ : Measure C(EuclideanSpace ℝ
          (Fin 2), ℝ)) = 0 := by
  let t (j : ℕ) := (y j : ℝ) / n j
  let Z (j : ℕ) := A j * x j
  let Q (j : ℕ) := envelopeB μ ρ (Z j) (n j) (t j)
  let w (j : ℕ) := upperWidth μ ρ (Z j) (n j) (t j)
  let p (j : ℕ) := upperSecant μ ρ (Z j) (n j) (t j)
  let b (j : ℕ) : UpperZeroFrame := ⟨σ, N j, t j, p j, Q j, w j⟩
  let φ (j : ℕ) := upperPenalty μ mode lam (p j) (w j / Q j)
  let D := 2 * M₀ / lam
  have hM : 0 ≤ M₀ := zero_le_one.trans hM₀
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨c, B, _, _, hc, _, _, hk, _, _, hW, hsc⟩ :=
    upper_tight_regime F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN
  obtain ⟨κ, hκ, hpen⟩ :=
    upper_penalty_estimates F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ
      mode lam hlam hlam₁ hmode
  obtain ⟨C, hC, havg⟩ := upper_zero_average_of_useful F hF P hP μ hμ κ hκ
  have hregular : ∀ᶠ j in atTop, ∀ i : Fin 2,
      StrictConvexOn ℝ univ (φ j i) ∧
      (∀ s, HasDerivAt (φ j i) (deriv (φ j i) s) s) ∧
      ∀ s v, |deriv (φ j i) s - deriv (φ j i) v| ≤ D * |s - v| := by
    filter_upwards [hpen] with j hj i
    apply upper_zero_penalty_regular μ mode lam (p j) (w j / Q j) M₀ hlam i _ (hφ j i)
    fin_cases i
    · exact fun s => (hj s).1
    · exact fun s => (hj s).2.1
  have hrep : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z, (b j).penalized μ (φ j) ω z = (U j ω z : EReal) :=
    hrepr
  let L : ℝ≥0 := ⟨M₀, hM⟩
  have hLip := sc_bal_limit_axis_bound_ae P U hU Λ hlim L (by
    filter_upwards [hregular, hrep] with j hj hr
    filter_upwards [hr] with ω hw
    exact upper_zero_lipschitz_penalized (b j) μ (φ j) ω (U j ω) hw L
      (fun i s => ((hj i).2.1 s).differentiableAt) (hφ j))
  have hdif := sc_bal_limit_differentiable_ae Λ (2 * L)
    (hLip.mono fun f hf => sc_bal_limit_lipschitz_of_axis_bound f L hf)
  let ξ (j : ℕ) := 1 / max 1 (Z j)
  have hξ (j : ℕ) : 0 < ξ j := one_div_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  have hZ : Tendsto Z atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hA
    filter_upwards [hA.eventually_ge_atTop 0] with j hj
    exact le_mul_of_one_le_right hj (hx j).1
  have hξlim : Tendsto ξ atTop (𝓝 0) := by
    simpa only [ξ, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun j => le_max_right (1 : ℝ) (Z j)) hZ)
  let E (j : ℕ) := (4 * D * (M₀ + 1) + C / 2 + 1) *
    (1 / (b j).gridWidth + (b j).gridWidth / (ξ j * Q j ^ 2))
  have hElim : Tendsto E atTop (𝓝 0) := by
    change Tendsto (fun j => (b j).gridWidth) atTop atTop at hW
    have h₁ : Tendsto (fun j => 1 / (b j).gridWidth) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hW
    have h₂ : Tendsto (fun j => (b j).gridWidth / (ξ j * Q j ^ 2)) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ hξlim
      · filter_upwards [hsc] with j hj
        exact div_nonneg hj.2.2.2.2.2.1.le (mul_nonneg (hξ j).le (sq_nonneg _))
      · filter_upwards [hsc] with j hj
        obtain ⟨hZj, _, hΛ, _, hQ, hwidth, _, _, hsq, _⟩ := hj
        have hZp : 0 < Z j := zero_lt_one.trans_le hZj
        have hWle : (b j).gridWidth ≤ w j := by
          have hw' : 0 ≤ w j := by
            change 0 < w j / (1 + (σ : ℝ) * t j) at hwidth
            exact ((div_pos_iff_of_pos_right (zero_lt_one.trans_le hΛ)).mp hwidth).le
          exact div_le_self hw' hΛ
        have h := (mul_le_mul_of_nonneg_left hWle (sq_nonneg (Z j))).trans hsq
        have hwQ : (b j).gridWidth ≤ Q j ^ 2 / Z j ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hZp)).mpr (by simpa only [mul_comm] using h)
        have hξeq : ξ j = 1 / Z j := by
          change 1 / max 1 (Z j) = 1 / Z j
          rw [max_eq_right (show 1 ≤ Z j from hZj)]
        calc
          _ ≤ (Q j ^ 2 / Z j ^ 2) / (ξ j * Q j ^ 2) :=
            div_le_div_of_nonneg_right hwQ (by positivity)
          _ = ξ j := by
            rw [hξeq]
            have hQ' : Q j ≠ 0 := (show 0 < Q j from hQ).ne'
            field_simp [hZp.ne', hQ']
    simpa only [mul_zero, add_zero] using (h₁.add h₂).const_mul (4 * D * (M₀ + 1) + C / 2 + 1)
  filter_upwards [hdif] with z hz
  refine ⟨hz, ?_⟩
  let win (j : ℕ) := scOfferSelect univ ((b j).twoOfferReal μ (φ j) (ξ j) z)
  have hm (j : ℕ) : Measurable (win j) :=
    measurable_scOfferSelect univ _ ((b j).measurable_twoOfferReal μ (φ j) (ξ j) z)
  have hwin : ∀ᶠ j in atTop,
      (∀ᵐ ω ∂P, ∀ r : ℝ, let a := win j (ω, r)
        (b j).twoOffer μ (φ j) (ξ j) r ω z a.1 a.2.1 a.2.2 =
          (b j).twoMin μ (φ j) (ξ j) r ω z) ∧
      |∫ r in (-(M₀ + 1))..(M₀ + 1), ∫ ω,
        (b j).shiftGradient (φ j) (ξ j) z (win j (ω, r)) ∂P| ≤ E j := by
    filter_upwards [hsc, hpen, hregular] with j hj hp hr
    obtain ⟨_, _, hΛ, _, hQ, hwidth, hNj, hNH, _, _, _, _, _, hlow⟩ := hj
    let V := upperLocalShortfall μ σ (n j) (t j) (Q j) (w j) (p j) c (1 / 4) (h + 1) 0
    have hVm := measurable_upperLocalShortfall μ σ (n j) (t j) (Q j) (w j) (p j) c (1 / 4) (h + 1) 0
    have hVfin : (∫⁻ ω, V ω ∂P) ≠ ⊤ := (hlow.trans_lt ENNReal.ofReal_lt_top).ne
    have hV := integrable_toReal_of_lintegral_ne_top hVm.aemeasurable hVfin
    have hK : ∀ᵐ ω ∂P, ∀ i k, -(V ω).toReal -
        (|(b j).startHeight i| + |(b j).endHeight k|) / 4 ≤ ((b j).kernel μ ω i k).toReal := by
      filter_upwards [ae_lt_top hVm hVfin] with ω hω i k
      have hn' : 0 < (n j : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hn j)
      have hh' := upper_tight_kernel_lower μ σ hk (n j) (t j) (Q j) (w j) (p j) c (h + 1)
        hn' hQ hc.le (by positivity) (zero_lt_one.trans_le hΛ) (N j) hNj hNH ω hω i k
      change ((-(V ω).toReal - (|(b j).startHeight i| + |(b j).endHeight k|) / 4 : ℝ) : EReal) ≤
        (b j).kernel μ ω i k at hh'
      rw [(b j).kernel_eq μ hk hNj, EReal.coe_le_coe_iff] at hh'
      simpa only [(b j).kernel_eq μ hk hNj, EReal.toReal_coe] using hh'
    have hφlo (i : Fin 2) (u : ℝ) : |u| / 2 ≤ φ j i u := by
      fin_cases i
      · exact (hp u).1
      · exact (hp u).2.1
    exact havg (b j) hk hNj hQ hwidth (φ j) (ξ j) (hξ j) z _ hV hK M₀ D hM₀ hD hφlo
      (fun i => (hr i).2.1) (fun i => (hr i).2.2) (hφ j) (hr 0).1
      (fun u => (hp u).2.2.1) (fun u => (hp u).2.2.2)
  let Pder (i : Fin 2) (f : Field) := -fderiv ℝ (⇑f) z (EuclideanSpace.single i 1)
  have hder : ∀ᵐ f ∂(Λ : Measure Field), ∀ (i : Fin 2) (ε : ℝ), ε = 1 ∨ ε = -1 →
      Tendsto (fun k : ℕ => scBalLimitDifference z (ε * (1 / ((k : ℝ) + 1))) M₀ i f)
        atTop (𝓝 (Pder i f)) := by
    filter_upwards [hz, hLip] with f hf hl i ε hε
    exact sc_bal_limit_clamped_quotients hf hl i ε hε
  have hmap : Λ.map id = Λ := Subtype.ext (Measure.map_id)
  have hh' := upper_zero_limit_weighted b μ φ P z U hU hrep Λ id continuous_id
    (by simpa only [hmap] using hlim)
    M₀ D (M₀ + 1) hM hD (le_add_of_nonneg_right zero_le_one) ξ E hξ hξlim hElim
    (hregular.mono fun j hr => ⟨fun i => (hr i).2.1, hφ j, fun i => (hr i).2.2⟩)
    win hm hwin Pder hder
  convert hh' using 1
  congr 1
  funext f
  dsimp only [Pder, sub_neg_eq_add, sub_eq_add_neg]
  ring

end FPPCurvature
