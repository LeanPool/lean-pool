/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import LeanPool.FPPFluctuations.Lattice.ScBal.Deterministic
import LeanPool.FPPFluctuations.Lattice.ScBal.Diagonal
import LeanPool.FPPFluctuations.Lattice.ScBal.Monge
import LeanPool.FPPFluctuations.Lattice.ScLim
import LeanPool.FPPFluctuations.Lattice.ScPen.Estimates
import LeanPool.FPPFluctuations.Lattice.ScTight
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.ScTight.Sequence
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Proposition balance from scales.tex, lines 523–538, given the derivative balance identities. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
local notation "diag" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1)

private theorem sc_bal_continuous_eval (z : Plane) : Continuous (fun f : Field => f z) :=
  continuous_eval.comp (continuous_id.prodMk continuous_const)

private theorem sc_bal_isClosed_monge :
    IsClosed {f : Field | IsMonge fun a b => f (scBalCenter a b)} := by
  let S (a₁ a₂ b₁ b₂ : ℝ) (_ : a₁ < a₂) (_ : b₁ < b₂) :=
    {f : Field | f (scBalCenter a₁ b₁) + f (scBalCenter a₂ b₂) ≤
      f (scBalCenter a₁ b₂) + f (scBalCenter a₂ b₁)}
  have heq : {f : Field | IsMonge fun a b => f (scBalCenter a b)} =
      ⋂ a₁, ⋂ a₂, ⋂ b₁, ⋂ b₂, ⋂ ha, ⋂ hb, S a₁ a₂ b₁ b₂ ha hb := by
    ext f
    simp only [mem_ofPred_eq, mem_iInter, IsMonge, S]
  rw [heq]
  refine isClosed_iInter fun a₁ => isClosed_iInter fun a₂ => isClosed_iInter fun b₁ =>
    isClosed_iInter fun b₂ => isClosed_iInter fun ha => isClosed_iInter fun hb => ?_
  exact isClosed_le ((sc_bal_continuous_eval _).add (sc_bal_continuous_eval _))
    ((sc_bal_continuous_eval _).add (sc_bal_continuous_eval _))

private theorem sc_bal_convex_profile (f : Field)
    (hinv : ∀ (z : Plane) (s : ℝ), f (z + s • diag) = f z)
    (hmonge : IsMonge fun a b => f (scBalCenter a b)) :
    ∃ H : ℝ → ℝ, Continuous H ∧ ConvexOn ℝ univ H ∧ ∀ z : Plane, f z = H (z 1 - z 0) := by
  let H (r : ℝ) := f (scBalCenter 0 r)
  have hc : Continuous (fun r : ℝ => scBalCenter 0 r) := by
    change Continuous (fun r : ℝ => EuclideanSpace.single 0 0 + EuclideanSpace.single 1 r)
    apply continuous_const.add
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun r : ℝ => (Pi.single (1 : Fin 2) r : Fin 2 → ℝ) 0)
      have hzero (r : ℝ) : (Pi.single (1 : Fin 2) r : Fin 2 → ℝ) 0 = 0 :=
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) r
      simp_rw [hzero]
      exact continuous_const
    · change Continuous (fun r : ℝ => (Pi.single (1 : Fin 2) r : Fin 2 → ℝ) 1)
      simp only [Pi.single_eq_same]
      exact continuous_id
  have heq (z : Plane) : f z = H (z 1 - z 0) := by
    have h := hinv z (-z 0)
    have hz : z + (-z 0) • diag = scBalCenter 0 (z 1 - z 0) := by
      ext i
      fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, sub_eq_add_neg]
    rw [hz] at h
    exact h.symm
  have hH := f.continuous.comp hc
  refine ⟨H, hH, convexOn_of_isMonge_comp_sub hH ?_, heq⟩
  intro a₁ a₂ b₁ b₂ ha hb
  have hh := hmonge a₁ a₂ b₁ b₂ ha hb
  simpa only [heq, scBalCenter_apply_zero, scBalCenter_apply_one] using hh

theorem sc_penalized_limit_convex_of_atom_lt_half_of_inputs
    (h_sc_penalized_limit_derivative_balance_of_atom_lt_half : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
      (_hρ' : ρ < 1 / 2)
      (X₀ : ℝ) (_hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
      (_ht : ∀ j, |(c j).t| ≤ 2) (_hA : ∀ j, 1 ≤ A j) (_hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
      (_hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
      (_hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
      (_hn : Tendsto (fun j => (c j).n) atTop atTop)
      (_hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
      (N : ℕ → ℕ) (h : ℝ) (_hh : 0 < h)
      (_hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h))
      (_hwQ : Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0))
      (d : ℝ) (_hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
      (mode : ScPenaltyChoice) (lam : ℝ) (_hlam : 0 < lam) (_hlam₁ : lam ≤ 1)
      (_hmode : match mode with
        | .symm M => 1 ≤ M ∧ d = 0
        | .asymm δ => 0 < δ ∧ 4 * δ < d)
      (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (_hU : ∀ j, Measurable (U j))
      (_hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
        (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω z = (U j ω z : EReal))
      (Λ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ))
      (_hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
        (Config 1)) (U j))
        atTop (𝓝 Λ)),
      ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
        let p : Fin 2 → C(EuclideanSpace ℝ (Fin 2), ℝ) → ℝ :=
          fun i f => - fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℝ) z (EuclideanSpace.single i 1)
        (∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
          DifferentiableAt ℝ (f : EuclideanSpace ℝ (Fin 2) → ℝ) z) ∧
        (∫ f, (p 0 f + p 1 f) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ))) = 0 ∧
        ∀ i : Fin 2, (∫ f, (p 0 f + p 1 f) * p i f
          ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ))) = 0)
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
    (hwQ : Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0))
    (d : ℝ) (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => 0 < δ ∧ 4 * δ < d)
    (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (hU : ∀ j, Measurable (U j))
    (hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
      (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω z = (U j ω z : EReal))
    (Λ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ))
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
      (Config 1)) (U j))
      atTop (𝓝 Λ)) :
    ∃ H : ℝ → ℝ, Continuous H ∧ ConvexOn ℝ univ H ∧
      ∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
        ∀ z : EuclideanSpace ℝ (Fin 2), f z = H (z 1 - z 0) := by
  classical
  let φ (j : ℕ) := (c j).penalty μ mode lam
  let ν (j : ℕ) := ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1)) (U j)
  obtain ⟨K, V, _, hV, hVLip, _⟩ :=
    sc_exists_penalized_tight_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀
      c A x ht hA hx hreg hQ hn hw N h hh hN d hd mode lam hlam hlam₁ hmode
  have hUeq : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, U j ω = V j ω := by
    filter_upwards [hrepr, hV] with j hUj hVj
    filter_upwards [hUj, hVj.1] with ω hω hω'
    ext z
    exact EReal.coe_eq_coe_iff.mp ((hω z).symm.trans (hω' z).1)
  have hULip : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, LipschitzWith K (U j ω : Plane → ℝ) :=
    hUeq.mono fun j hj => hj.mono fun ω hω => hω ▸ hVLip j ω
  have hattain : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z,
      (c j).penalized μ 0 (N j) (φ j) ω z = (U j ω z : EReal) ∧
      ∃ i k : ℤ, (c j).penaltyPair μ 0 (N j) (φ j) ω z i k = (U j ω z : EReal) := by
    filter_upwards [hUeq, hV] with j hUj hVj
    filter_upwards [hUj, hVj.1] with ω hω hω'
    rw [hω]
    exact hω'
  have hLipClosed : IsClosed {f : Field | LipschitzWith K (f : Plane → ℝ)} :=
    (isClosed_setOfPred_lipschitzWith K).preimage continuous_coeFun
  have hΛLip : ∀ᵐ (f : Field) ∂(Λ : Measure Field), LipschitzWith K (f : Plane → ℝ) :=
    sc_ae_closed_of_law_limit ν Λ hlim _ hLipClosed (hULip.mono fun j hj =>
      (ae_map_iff (hU j).aemeasurable hLipClosed.measurableSet).mpr hj)
  have hbal := h_sc_penalized_limit_derivative_balance_of_atom_lt_half F hexp hatom P hP μ hμ
    ρ hρ hρ' X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN hwQ d hd mode lam hlam hlam₁
    hmode U hU hrepr Λ hlim
  have hinv := sc_bal_ae_diag_invariant Λ K hΛLip (hbal.mono fun _ hz => hz.2.2)
  have hN₂ : ∀ᶠ j in atTop, 2 ≤ N j :=
    (sc_tight_eventually_scale μ c N hh hn hw hN 0 zero_lt_one).mono fun _ hj => hj.2.2.1
  obtain ⟨q, hq, hscale⟩ :=
    sc_tight_exists_scale_lower μ hρ hρ' c A x ht hA (fun j => (hx j).1) hQ
  have hwidth : Tendsto (fun j => (c j).width μ) atTop atTop := by
    apply tendsto_atTop_mono (fun j => (mul_le_mul_of_nonneg_left (hscale j).1 hq.le).trans (hscale
      j).2.1)
    exact (((tendsto_rpow_atTop hρ).comp (tendsto_natCast_atTop_atTop.comp hn)).const_mul_atTop
      hq).const_mul_atTop hq
  have hwindow := sc_penalized_window_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
    X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN d hd mode lam hlam hlam₁ hmode
  obtain ⟨f₀, hf₀⟩ := sc_bal_limit_deterministic F P hP c μ N φ hwidth U hU hrepr K hULip
    Λ hlim hinv (by
      intro z ε hε
      let B := max |z 0| |z 1| + 1
      have hB : 0 < B := add_pos_of_nonneg_of_pos ((abs_nonneg _).trans (le_max_left _ _))
        zero_lt_one
      obtain ⟨L, hL, hbad⟩ := hwindow B ε hB hε
      refine ⟨L, hL, ?_⟩
      filter_upwards [hbad, hattain, hN₂] with j hbadj hattj hNj
      have hgeo := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F
        (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP
      refine (measure_mono_ae ?_).trans hbadj
      filter_upwards [hattj, hgeo] with ω hω hg
      intro hne
      obtain ⟨hr, i, k, hk⟩ := hω z
      have hm := hk.trans hr.symm
      obtain ⟨p, hp, _, hpc⟩ := hg 0 (N j) (by exact_mod_cast hNj)
        (vtx 0 i) (vtx (N j) k) (sc_tight_start_inStrip (N j) i) (sc_tight_end_inStrip (N j) k)
      refine ⟨z, i, k, (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one),
        (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one), hm, Or.inr (Or.inr
          ⟨p, hp, hpc, ?_⟩)⟩
      by_contra hb
      have hband (a) (ha : a ∈ p.support) : |scCoordY (c j).t ((c j).width μ) a| ≤ L :=
        le_of_not_gt fun ha' => hb ⟨a, ha, ha'⟩
      exact hne ((sc_bal_windowCost_eq (c j) μ (N j) hNj (φ j) z L ω i k hm p hp hpc hband).trans
        hr))
  obtain ⟨_, _, _, _, _, _, hpen⟩ := sc_penalty_estimates μ
    (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ)
    c ht hw d hd mode lam hlam hlam₁ hmode
  have hΛMonge : ∀ᵐ f ∂(Λ : Measure Field), IsMonge fun a b => f (scBalCenter a b) := by
    apply sc_ae_closed_of_law_limit ν Λ hlim _ sc_bal_isClosed_monge
    filter_upwards [hN₂, hpen, hattain] with j hNj hp hj
    apply (ae_map_iff (hU j).aemeasurable sc_bal_isClosed_monge.measurableSet).mpr
    exact hj.mono fun ω hω => sc_bal_penalized_monge (c j) μ (N j) hNj ω (φ j)
      (fun i => (hp i).1.convexOn) (U j ω) hω
  obtain ⟨f, hf, hfi, hfm⟩ := (hf₀.and (hinv.and hΛMonge)).exists
  obtain ⟨H, hH, hconv, hreprH⟩ := sc_bal_convex_profile f hfi hfm
  exact ⟨H, hH, hconv, hf₀.mono fun g hg => (hg.trans hf.symm) ▸ hreprH⟩

end FPPLattice
