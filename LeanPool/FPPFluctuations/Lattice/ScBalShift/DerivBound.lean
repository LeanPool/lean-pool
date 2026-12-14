/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScBalShift.Defs
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanPool.FPPFluctuations.Lattice.CorCharge.Uniform
import LeanPool.FPPFluctuations.Lattice.CorMove.Comparison
import LeanPool.FPPFluctuations.Lattice.ScBalShift.Frame
import LeanPool.FPPFluctuations.Lattice.ScBalShift.Minimum
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.ScTight.Sequence
import LeanPool.FPPFluctuations.Lattice.ScTightGlobal.Allowance
import LeanPool.FPPFluctuations.Lattice.ScPen.Estimates
import LeanPool.FPPFluctuations.Lattice.CorContact.Axis
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.PowPinMonge
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Integrated two-offer derivative comparison with the common derivative bound
from scales.tex, lines 468–516. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem sc_exists_two_offer_avgshift_derivBound_of_atom_lt_half_of_inputs
    (h_corShiftCharge_lintegral_le : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
          ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
            corOrderedOffers S T G H (corVertical μ k - κ) →
            (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
            (∫⁻ c : ℝ, ∫⁻ ω, corShiftCharge k N S T G H f c ω ∂P) ≤ ENNReal.ofReal C)
    (h_exists_coupling_corBest_le_add_corShiftCharge : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ) (k N i₀ i₁ σ : ℤ)
        (_hk : |k| ≤ 1) (_hN : 2 ≤ N) (_hI : i₀ ≤ i₁) (_hσ : |σ| = 1)
        (G H f : ℤ → ℝ)
        (_hG : ∀ x y : ℤ, |G x - G y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|)
        (_hH : ∀ x y : ℤ, |H x - H y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|)
        (_hf : ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|)
        (_horder : StrictMonoOn (fun x => G x - H x) (Icc i₀ i₁)),
        let S := Finset.Icc i₀ i₁
        ∀ᵐ c ∂(volume : Measure ℝ), ∃ Q : Measure (Config 1 × Config 1),
          Measure.map Prod.fst Q = P ∧ Measure.map Prod.snd Q = P ∧
          ∀ᵐ ω ∂Q, ∀ (a : Bool) (i : S) (j : ℤ)
            (p : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j)),
            p.IsPath → corWalkIn (corStripEdges k 0 N) p →
            (((if a then G i else H i + c) + (walkCost ω.1 p : ℝ) + f j : ℝ) : EReal) =
              corBest k N (↑S) (↑S) G H f c ω.1 →
            corBest k N univ univ G H f c ω.2 ≤
              corBest k N (↑S) (↑S) G H f c ω.1 +
              (corShiftCharge k N S S G H f c ω.1 : EReal) +
              ((if a then G (i + σ) - G i + f (j + σ) - f j else 0 : ℝ) : EReal))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    (hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h))
    (d : ℝ) (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => 0 < δ ∧ 4 * δ < d)
    (ξ : ℕ → ℝ) (hξ : ∀ j, 0 < ξ j) :
    ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧
      (∀ᶠ j in atTop, ∀ (i : Fin 2) (u : ℝ), |deriv ((c j).penalty μ mode lam i) u| ≤ L) ∧
      ∀ z : EuclideanSpace ℝ (Fin 2),
        ∃ win : ℕ → Config 1 × ℝ → Bool × ℤ × ℤ,
          (∀ j, Measurable (win j)) ∧ ∀ᶠ j in atTop,
            let b := c j
            let φ := b.penalty μ mode lam
            (∀ᵐ ω ∂P, ∀ r : ℝ,
              let a := win j (ω, r)
              b.twoOffer μ (N j) φ (ξ j) r ω z a.1 a.2.1 a.2.2 =
                b.twoMin μ (N j) φ (ξ j) r ω z) ∧
            |∫ r in (-(L + 1))..(L + 1), ∫ ω,
              let a := win j (ω, r)
              if a.1 then deriv (φ 0) (b.startHeight μ a.2.1 - z 0 + ξ j) +
                deriv (φ 1) (b.endHeight μ (N j) a.2.2 - z 1) else 0 ∂P| ≤
                C * (1 / b.width μ + b.width μ / (ξ j * b.Q ^ 2)) := by
  obtain ⟨κ, L, D, hκ, hL, hD, hpen⟩ := sc_penalty_estimates μ
    (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ)
    c ht hw d hd mode lam hlam hlam₁ hmode
  obtain ⟨C, hC, hcharge⟩ := h_corShiftCharge_lintegral_le F hexp hatom P hP μ hμ κ hκ
  obtain ⟨B, β, hB, hβ, hlower⟩ := sc_tight_exists_shortfall_tail
    F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN
  have hF : Integrable (fun u : ℝ≥0 => (u : ℝ)) F := by
    obtain ⟨r, hr, hint⟩ := hexp
    exact integrable_coe_of_exp hr hint
  have hgeo := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP
  refine ⟨L, 4 * D * (L + 1) + C / 2 + 1, hL, by positivity, ?_, fun z => ?_⟩
  · exact hpen.mono fun _ hp i u => ((hp i).2.1 u).2.2.1
  let cost (j : ℕ) := (c j).twoOfferReal μ (N j) ((c j).penalty μ mode lam) (ξ j) z
  let win (j : ℕ) := scOfferSelect univ (cost j)
  refine ⟨win, fun j => measurable_scOfferSelect univ (cost j)
    ((c j).measurable_twoOfferReal μ (N j) ((c j).penalty μ mode lam) (ξ j) z), ?_⟩
  filter_upwards [hpen, hlower] with j hp hlo
  let b := c j
  let φ := b.penalty μ mode lam
  let a (i k : ℤ) := β * |b.startHeight μ i - b.endHeight μ (N j) k| -
    (|b.startHeight μ i| + |b.endHeight μ (N j) k|) / 4
  let Z (ω : Config 1) := (b.freeKernelShortfall μ 0 (N j) a ω).toReal
  obtain ⟨_, hZint, hZ⟩ := b.freeKernelShortfall_ae_lt_top_integrable μ 0 (N j) a P
    hB.le hβ hlo.2
  have hfree : ∀ᵐ ω ∂P, ∀ i k, -(Z ω) -
      (|b.startHeight μ i| + |b.endHeight μ (N j) k|) / 4 ≤ b.freeKernel μ 0 (N j) ω i k := by
    filter_upwards [hZ] with ω hω i k
    have hh := hω i k
    change β * |b.startHeight μ i - b.endHeight μ (N j) k| -
      (|b.startHeight μ i| + |b.endHeight μ (N j) k|) / 4 - Z ω ≤
        b.freeKernel μ 0 (N j) ω i k at hh
    have hβ₀ := mul_nonneg hβ.le (abs_nonneg (b.startHeight μ i - b.endHeight μ (N j) k))
    linarith only [hβ₀, hh]
  have hφ (i : Fin 2) (u : ℝ) : |u| / 2 ≤ φ i u := ((hp i).2.1 u).1
  have hder (i : Fin 2) (u : ℝ) : HasDerivAt (φ i) (deriv (φ i) u) u := ((hp i).2.1 u).2.1
  have hderB (i : Fin 2) (u : ℝ) : |deriv (φ i) u| ≤ L := ((hp i).2.1 u).2.2.1
  have hderLip (i : Fin 2) (u v : ℝ) : |deriv (φ i) u - deriv (φ i) v| ≤ D * |u - v| :=
    (hp i).2.2 u v
  have hg : ∀ᵐ ω ∂P, ∀ i k : ℤ, ∃ p : (latticeGraph 1).Walk (vtx 0 i) (vtx (N j) k),
      IsStripWalk 0 (N j) p ∧ p.IsPath ∧ (walkCost ω p : ℝ≥0∞) =
        stripTime 0 (N j) ω (vtx 0 i) (vtx (N j) k) :=
    hgeo.mono fun _ he i k => he 0 (N j) (by exact_mod_cast hlo.1) _ _
      (sc_tight_start_inStrip (N j) i) (sc_tight_end_inStrip (N j) k)
  constructor
  · filter_upwards [hfree] with ω hω r
    let u := win j (ω, r)
    have hm := sc_offer_select_spec univ (cost j) (ω, r)
      (b.exists_twoOfferReal_minimizer μ (N j) hlo.1 φ (ξ j) z (ω, r) (Z ω) hω hφ (mem_univ _))
    exact (b.twoMin_eq_of_minimizer μ (N j) hlo.1 φ (ξ j) z (ω, r) u
      (fun t => hm.2 t (mem_univ _))).symm
  · let G := b.shiftStart μ (φ 0) (z 0 - ξ j)
    let H := b.shiftStart μ (φ 0) (z 0 + ξ j)
    let f := b.shiftEnd μ (N j) (φ 1) (z 1)
    have hgap (i : Fin 2) (u : ℝ) :
        |(if i = 0 then b.secant μ else -b.secant μ) + b.Q / b.width μ * deriv (φ i) u| ≤
          corVertical μ 0 - κ := by
      rw [cor_contact_zero_vertical]
      exact ((hp i).2.1 u).2.2.2
    have hstart (v : ℝ) (i k : ℤ) :
        |b.shiftStart μ (φ 0) v i - b.shiftStart μ (φ 0) v k| ≤
          (corVertical μ 0 - κ) * |(i : ℝ) - k| := by
      have hh := sc_shift_physical_lipschitz (a := 0) (s := v) (hder 0)
        (fun u => by simpa only [ite_true] using hgap 0 u) (i : ℝ) (k : ℝ)
      simpa only [sub_zero, ScStripFrame.shiftStart, ScStripFrame.startHeight] using hh
    have hf (i k : ℤ) : |f i - f k| ≤ (corVertical μ 0 - κ) * |(i : ℝ) - k| := by
      have hne : (1 : Fin 2) ≠ 0 := by decide
      have hh := sc_shift_physical_lipschitz (a := b.t * N j) (s := z 1) (hder 1)
        (fun u => by simpa only [hne, ite_false] using hgap 1 u) (i : ℝ) (k : ℝ)
      exact hh
    have hord (m n : ℤ) : StrictMonoOn (fun i => G i - H i) (Icc m n) :=
      (sc_shift_strictMono_offer_diff b μ (hp 0).1 (hder 0) (hξ j) (z 0)).strictMonoOn _
    have hN₂ : (2 : ℤ) ≤ N j := by exact_mod_cast hlo.1
    have hk : |(0 : ℤ)| ≤ 1 := by norm_num
    have hI (n : ℕ) : -(n : ℤ) ≤ n := (neg_nonpos.mpr (Int.natCast_nonneg n)).trans
      (Int.natCast_nonneg n)
    exact b.avgshift_frame μ (N j) hlo.1 φ (ξ j) (hξ j) z P Z hZint hfree
      (pow_integrable_stripTime_toReal F hF P hP hlo.1 0 0) hg L D C hL hD.le hC.le
      hφ hder hderLip hderB
      (fun n => hcharge 0 (N j) hk hN₂ _ _ G H f
        (Or.inl ⟨_, _, hI n, rfl, rfl, hstart _, hstart _, by rw [Finset.coe_Icc]; exact hord _ _⟩)
          hf)
      (fun σ hσ n => h_exists_coupling_corBest_le_add_corShiftCharge F hexp hatom P hP μ hμ κ hκ
        0 (N j) (-(n : ℤ)) n σ hk hN₂ (hI n) hσ G H f (hstart _) (hstart _) hf (hord _ _))

theorem sc_exists_two_offer_avgshift_derivBound_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    (hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h))
    (d : ℝ) (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => 0 < δ ∧ 4 * δ < d)
    (ξ : ℕ → ℝ) (hξ : ∀ j, 0 < ξ j) :
    ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧
      (∀ᶠ j in atTop, ∀ (i : Fin 2) (u : ℝ), |deriv ((c j).penalty μ mode lam i) u| ≤ L) ∧
      ∀ z : EuclideanSpace ℝ (Fin 2),
        ∃ win : ℕ → Config 1 × ℝ → Bool × ℤ × ℤ,
          (∀ j, Measurable (win j)) ∧ ∀ᶠ j in atTop,
            let b := c j
            let φ := b.penalty μ mode lam
            (∀ᵐ ω ∂P, ∀ r : ℝ,
              let a := win j (ω, r)
              b.twoOffer μ (N j) φ (ξ j) r ω z a.1 a.2.1 a.2.2 =
                b.twoMin μ (N j) φ (ξ j) r ω z) ∧
            |∫ r in (-(L + 1))..(L + 1), ∫ ω,
              let a := win j (ω, r)
              if a.1 then deriv (φ 0) (b.startHeight μ a.2.1 - z 0 + ξ j) +
                deriv (φ 1) (b.endHeight μ (N j) a.2.2 - z 1) else 0 ∂P| ≤
                C * (1 / b.width μ + b.width μ / (ξ j * b.Q ^ 2)) :=
  sc_exists_two_offer_avgshift_derivBound_of_atom_lt_half_of_inputs
    corShiftCharge_lintegral_le
    (fun F _ hexp hmin => exists_coupling_corBest_le_add_corShiftCharge F hexp
      (zero_atom_lt_bondCriticalProb_of_minWeight hmin))
    F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN
    d hd mode lam hlam hlam₁ hmode ξ hξ

end FPPLattice
