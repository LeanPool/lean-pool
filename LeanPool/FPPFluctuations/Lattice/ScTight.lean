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
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import LeanPool.FPPFluctuations.Lattice.ScTight.Representative
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.ScTight.Sequence
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPFluctuations.Lattice.ScTight.Upper
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk
import LeanPool.FPPFluctuations.Lattice.ScTightLoc
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.ScPen.Estimates
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! Attainment, tightness, and localization of the penalized strip minimum
in scales.tex, lines 428–459. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem sc_tight_union_budget {P : Measure (Config 1)} {E G : Set (Config 1)}
    {ε : ℝ} (hε : 0 < ε) (hE : P E ≤ ENNReal.ofReal (ε / 2))
    (hG : P G ≤ ENNReal.ofReal (ε / 2)) : P (E ∪ G) ≤ ENNReal.ofReal ε := by
  refine (measure_union_le _ _).trans ((add_le_add hE hG).trans ?_)
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

private theorem sc_tight_lower_measure (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (P : Measure (Config 1)) {β Z ε : ℝ} (hβ : 0 ≤ β)
    (htail : P {ω | ∃ i k : ℤ, b.freeKernel μ 0 N ω i k <
      β * |b.startHeight μ i - b.endHeight μ N k| -
        (|b.startHeight μ i| + |b.endHeight μ N k|) / 4 - Z} ≤ ENNReal.ofReal ε) :
    P {ω | ∃ i k : ℤ, b.freeKernel μ 0 N ω i k <
       -Z - (|b.startHeight μ i| + |b.endHeight μ N k|) / 4} ≤ ENNReal.ofReal ε := by
  refine (measure_mono ?_).trans htail
  rintro ω ⟨i, k, hk⟩
  have hn := mul_nonneg hβ (abs_nonneg (b.startHeight μ i - b.endHeight μ N k))
  exact ⟨i, k, hk.trans_le (by linarith only [hn])⟩

private theorem sc_tight_single_tail (P : Measure (Config 1)) [IsFiniteMeasure P]
    (f : Config 1 → ℝ) (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ P {ω | M < |f ω|} ≤ ENNReal.ofReal ε := by
  let E (r : ℝ) := {ω | r < |f ω|}
  have hE (r : ℝ) : MeasurableSet (E r) := by
    simpa only [Real.norm_eq_abs] using measurableSet_lt (measurable_const (a := r)) hf.norm
  have hEmpty : (⋂ r, E r) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun ω hω => ?_
    exact lt_irrefl _ (show |f ω| < |f ω| from mem_iInter.mp hω (|f ω|))
  have h := tendsto_measure_iInter_atTop (μ := P) (fun r => (hE r).nullMeasurableSet)
    (show Antitone E from fun _ _ hab _ hω => hab.trans_lt hω) ⟨0, measure_ne_top _ _⟩
  rw [hEmpty, measure_empty] at h
  obtain ⟨M, hM, hp⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (h.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨M, hM, hp.le⟩

private theorem sc_tight_all_tails (P : Measure (Config 1)) [IsFiniteMeasure P]
    (f : ℕ → Config 1 → ℝ) (hf : ∀ j, Measurable (f j)) {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 < M)
    (hlarge : ∀ᶠ j in atTop, P {ω | M < |f j ω|} ≤ ENNReal.ofReal ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ j, P {ω | B < |f j ω|} ≤ ENNReal.ofReal ε := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp hlarge
  have hsmall (n : ℕ) : ∃ B : ℝ, 0 < B ∧ M ≤ B ∧
      ∀ j < n, P {ω | B < |f j ω|} ≤ ENNReal.ofReal ε := by
    induction n with
    | zero => exact ⟨M, hM, le_rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | succ n ih =>
        obtain ⟨B, hB, hMB, hp⟩ := ih
        obtain ⟨D, _, hD⟩ := sc_tight_single_tail P (f n) (hf n) hε
        refine ⟨max B D, hB.trans_le (le_max_left _ _), hMB.trans (le_max_left _ _), fun j hj => ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
        · exact (measure_mono (fun _ h => (le_max_left B D).trans_lt h)).trans (hp j hj')
        · exact (measure_mono (fun _ h => (le_max_right B D).trans_lt h)).trans hD
  obtain ⟨B, hB, hMB, hs⟩ := hsmall m
  refine ⟨B, hB, fun j => ?_⟩
  rcases lt_or_ge j m with hj | hj
  · exact hs j hj
  · exact (measure_mono (fun _ h => hMB.trans_lt h)).trans (hm j hj)

theorem sc_penalized_endpoint_collapse_of_atom_lt_half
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
    (d : ℝ) (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ Z : ℝ, 0 < Z ∧
      ∀ (mode : ScPenaltyChoice) (lam : ℝ), 0 < lam → lam ≤ 1 →
        (match mode with
          | .symm M => 1 ≤ M ∧ d = 0
          | .asymm δ => 0 < δ ∧ 4 * δ < d) →
        ∀ᶠ j in atTop,
          let b := c j
          let φ := b.penalty μ mode lam
          P {ω | ∃ i k : ℤ,
            b.penaltyPair μ 0 (N j) φ ω 0 i k = b.penalized μ 0 (N j) φ ω 0 ∧
            let mass := |b.startHeight μ i| + |b.endHeight μ (N j) k|
            (match mode with
              | .symm M => 2 * M * lam + M / b.width μ + Z < (M - 1 / 4) * mass
              | .asymm _ => C * lam + C / b.width μ + Z < mass / 4)} ≤ ENNReal.ofReal ε := by
  obtain ⟨q, hq, hscale⟩ :=
    sc_tight_exists_scale_lower μ hρ hρ' c A x ht hA (fun j => (hx j).1) hQ
  have hsec (j : ℕ) : |(c j).secant μ| ≤ μ.val (pt2 0 1) := by
    have hr := div_pos (c j).hQ ((c j).sc_tight_width_pos μ)
    linarith only [(hscale j).2.2, hr]
  obtain ⟨C, hC, htestPen⟩ := sc_tight_penalty_test_bound μ c N d hd hsec
  obtain ⟨D, β, hD, hβ, hlower⟩ := sc_tight_exists_shortfall_tail
    F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN
  have hstrict := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨Z, hZ, hZtail⟩ := sc_tight_choose_allowance (C := D) hβ (half_pos hε)
  obtain ⟨R, hR, htest⟩ := sc_tight_exists_test_walk
    F hexp hatom P hP μ hμ ρ hρ hρ' c A x ht hA (fun j => (hx j).1) hreg hQ hn hw N h hh hN
    (half_pos (half_pos hε))
  refine ⟨Z + (R + 1), by positivity, fun mode lam hlam hlam₁ hmode => ?_⟩
  obtain ⟨κ, _, _, hκ, _, _, hpen⟩ :=
    sc_penalty_estimates μ hstrict c ht hw d hd mode lam hlam hlam₁ hmode
  let φ (j : ℕ) := (c j).penalty μ mode lam
  have hdiff : ∀ᶠ j in atTop, 2 ≤ N j ∧ (∀ i s, DifferentiableAt ℝ (φ j i) s) ∧
      ∀ i s, |(if i = 0 then (c j).secant μ else -(c j).secant μ) +
        (c j).Q / (c j).width μ * deriv (φ j i) s| ≤ μ.val (pt2 0 1) - κ := by
    filter_upwards [hpen, hlower] with j hp hn'
    exact ⟨hn'.1, fun i s => ((hp i).2.1 s).2.1.differentiableAt, fun i s => ((hp i).2.1 s).2.2.2⟩
  have hupper := sc_tight_trim_test F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP
    μ hμ c N hn hq hρ
    (fun j => (hscale j).1) φ hκ hdiff (half_pos hε) htest
  filter_upwards [hlower, hpen, hupper, htestPen mode lam hlam hmode] with j hj hp hu htp
  let b := c j
  let E := {ω | ∃ i k : ℤ, b.freeKernel μ 0 (N j) ω i k <
    -Z - (|b.startHeight μ i| + |b.endHeight μ (N j) k|) / 4}
  let G := {ω | ((R + 1 + φ j 0 0 + φ j 1 (b.endHeight μ (N j) ⌊b.t * N j⌋) : ℝ) : EReal) <
    b.penalized μ 0 (N j) (φ j) ω 0}
  have he : P E ≤ ENNReal.ofReal (ε / 2) :=
    sc_tight_lower_measure b μ (N j) P hβ.le
      ((hj.2 Z hZ.le).trans (ENNReal.ofReal_le_ofReal hZtail))
  refine (measure_mono (t := E ∪ G) ?_).trans (sc_tight_union_budget hε he hu)
  rintro ω ⟨i, k, heq, hbad⟩
  by_contra hb
  have hn' := not_or.mp (show ¬ (ω ∈ E ∨ ω ∈ G) from hb)
  have hlo (u v : ℤ) := le_of_not_gt (fun hl => hn'.1 ⟨u, v, hl⟩)
  have hup : b.penalized μ 0 (N j) (φ j) ω 0 ≤
      ((R + 1 + φ j 0 0 + φ j 1 (b.endHeight μ (N j) ⌊b.t * N j⌋) : ℝ) : EReal) :=
    le_of_not_gt hn'.2
  cases mode with
  | symm M =>
      have hM : 0 ≤ M := zero_le_one.trans hmode.1
      have hh := b.sc_tight_pair_lower μ (N j) (φ j) ω 0 hlo
        (sc_tight_symm_coercive b μ hM) hM i k
      have hc := EReal.coe_le_coe_iff.mp (hh.trans (heq.le.trans hup))
      simp only [PiLp.zero_apply, abs_zero, add_zero, mul_zero, sub_zero] at hc
      change φ j 0 0 + φ j 1 (b.endHeight μ (N j) ⌊b.t * N j⌋) ≤
        2 * M * lam + M / b.width μ at htp
      change 2 * M * lam + M / b.width μ + (Z + (R + 1)) <
        (M - 1 / 4) * (|b.startHeight μ i| + |b.endHeight μ (N j) k|) at hbad
      linarith only [hc, htp, hbad]
  | asymm δ =>
      have hh := b.sc_tight_pair_lower μ (N j) (φ j) ω 0 hlo
        (a := 1 / 2) (fun l s => by linarith only [((hp l).2.1 s).1]) (by norm_num) i k
      have hc := EReal.coe_le_coe_iff.mp (hh.trans (heq.le.trans hup))
      simp only [PiLp.zero_apply, abs_zero, add_zero, mul_zero, sub_zero] at hc
      change φ j 0 0 + φ j 1 (b.endHeight μ (N j) ⌊b.t * N j⌋) ≤
        C * lam + C / b.width μ at htp
      change C * lam + C / b.width μ + (Z + (R + 1)) <
        (|b.startHeight μ i| + |b.endHeight μ (N j) k|) / 4 at hbad
      linarith only [hc, htp, hbad]

theorem sc_exists_penalized_tight_of_atom_lt_half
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
      | .asymm δ => 0 < δ ∧ 4 * δ < d) :
    ∃ (L : ℝ≥0) (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)),
      (∀ j, Measurable (U j)) ∧
      (∀ᶠ j in atTop,
        (∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
          (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω z = (U j ω z : EReal) ∧
          ∃ i k : ℤ, (c j).penaltyPair μ 0 (N j) ((c j).penalty μ mode lam) ω z i k =
            (U j ω z : EReal)) ∧
        ∀ z : EuclideanSpace ℝ (Fin 2), Integrable (fun ω => U j ω z) P) ∧
      (∀ j ω, LipschitzWith L (U j ω : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ j, P {ω | M < |U j ω 0|} ≤ ENNReal.ofReal ε := by
  obtain ⟨q, hq, hscale⟩ :=
    sc_tight_exists_scale_lower μ hρ hρ' c A x ht hA (fun j => (hx j).1) hQ
  obtain ⟨D, β, hD, hβ, hlower⟩ := sc_tight_exists_shortfall_tail
    F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN
  have hstrict := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨κ, K, _, hκ, hK, _, hpen⟩ :=
    sc_penalty_estimates μ hstrict c ht hw d hd mode lam hlam hlam₁ hmode
  let L : ℝ≥0 := ⟨K, zero_le_one.trans hK⟩
  let φ (j : ℕ) := (c j).penalty μ mode lam
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hlower.and hpen)
  have hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F := by
    obtain ⟨r, hr, hint⟩ := hexp
    exact integrable_coe_of_exp hr hint
  have hlocal (j : ℕ) :
      ∃ U : Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ),
        Measurable U ∧ (∀ ω, LipschitzWith (2 * L) (U ω : _ → ℝ)) ∧
        (∀ z, Integrable (fun ω => U ω z) P) ∧
        (m ≤ j → ∀ᵐ ω ∂P, ∀ z, (c j).penalized μ 0 (N j) (φ j) ω z = (U ω z : EReal) ∧
          ∃ i k, (c j).penaltyPair μ 0 (N j) (φ j) ω z i k = (U ω z : EReal)) := by
    by_cases hj : m ≤ j
    · obtain ⟨⟨hNj, htail⟩, hp⟩ := hm j hj
      let b := c j
      let a (i k : ℤ) := β * |b.startHeight μ i - b.endHeight μ (N j) k| -
        (|b.startHeight μ i| + |b.endHeight μ (N j) k|) / 4
      let Y := b.freeKernelShortfall μ 0 (N j) a
      let G := {ω | Y ω < ⊤}
      have hG : MeasurableSet G :=
        measurableSet_lt (b.measurable_freeKernelShortfall μ 0 (N j) a) measurable_const
      obtain ⟨hfin, hInt, _⟩ := b.freeKernelShortfall_ae_lt_top_integrable μ 0 (N j) a P
        hD.le hβ htail
      have hfree (ω : Config 1) (hω : ω ∈ G) (i k : ℤ) :
          -(Y ω).toReal - (|b.startHeight μ i| + |b.endHeight μ (N j) k|) / 4 ≤
            b.freeKernel μ 0 (N j) ω i k := by
        have hshort : ENNReal.ofReal (a i k - b.freeKernel μ 0 (N j) ω i k) ≤ Y ω :=
          le_iSup₂ (f := fun i k => ENNReal.ofReal (a i k - b.freeKernel μ 0 (N j) ω i k)) i k
        have hh := ENNReal.toReal_mono (ne_of_lt (show Y ω < ⊤ from hω)) hshort
        rw [ENNReal.toReal_ofReal'] at hh
        have hh' := (le_max_left _ _).trans hh
        dsimp only [a] at hh'
        have hb := mul_nonneg hβ.le (abs_nonneg (b.startHeight μ i - b.endHeight μ (N j) k))
        linarith only [hh', hb]
      have hLip (l : Fin 2) (s t : ℝ) :
          |φ j l s - φ j l t| ≤ (L : ℝ) * |s - t| :=
        sc_tight_penalty_lipschitz (fun u => ((hp l).2.1 u).2.1.differentiableAt)
          (fun u => ((hp l).2.1 u).2.2.1) s t
      obtain ⟨U, hUmeas, hUlip, hUeq, hUint⟩ :=
        b.sc_tight_exists_representative μ (N j) hNj (φ j) L hLip
          (fun l s => ((hp l).2.1 s).1) P F hP hF (fun ω => (Y ω).toReal) hInt G hG hfin hfree
      exact ⟨U, hUmeas, hUlip, hUint, fun _ => hfin.mono hUeq⟩
    · exact ⟨fun _ => ContinuousMap.const _ 0, measurable_const,
        fun _ => LipschitzWith.const' 0, fun _ => integrable_const 0, fun hmj => (hj hmj).elim⟩
  choose U hUmeas hUlip hUint hUeq using hlocal
  refine ⟨2 * L, U, hUmeas, ?_, hUlip, fun ε hε => ?_⟩
  · filter_upwards [eventually_ge_atTop m] with j hj
    exact ⟨hUeq j hj, hUint j⟩
  have hsec (j : ℕ) : |(c j).secant μ| ≤ μ.val (pt2 0 1) := by
    have hr := div_pos (c j).hQ ((c j).sc_tight_width_pos μ)
    linarith only [(hscale j).2.2, hr]
  obtain ⟨C, hC, htestPen⟩ := sc_tight_penalty_test_bound μ c N d hd hsec
  let J := match mode with
    | .symm M => M
    | .asymm _ => C
  have hJ : 0 < J := by
    cases mode with
    | symm M => exact zero_lt_one.trans_le hmode.1
    | asymm δ => exact hC
  have hwidth (j : ℕ) : q * q ≤ (c j).width μ := by
    have hn' : (1 : ℝ) ≤ (c j).n := by exact_mod_cast (c j).hn
    have hqQ : q ≤ (c j).Q := by
      have hh := mul_le_mul_of_nonneg_left (Real.one_le_rpow hn' hρ.le) hq.le
      exact (by simpa only [mul_one] using hh : q ≤ q * ((c j).n : ℝ) ^ ρ).trans (hscale j).1
    exact (mul_le_mul_of_nonneg_left hqQ hq.le).trans (hscale j).2.1
  obtain ⟨R, hR, htest⟩ := sc_tight_exists_test_walk
    F hexp hatom P hP μ hμ ρ hρ hρ' c A x ht hA (fun j => (hx j).1) hreg hQ hn hw N h hh hN
    (half_pos (half_pos hε))
  obtain ⟨Z, hZ, hZtail⟩ := sc_tight_choose_allowance (C := D) hβ (half_pos hε)
  have hdiff : ∀ᶠ j in atTop, 2 ≤ N j ∧ (∀ i s, DifferentiableAt ℝ (φ j i) s) ∧
      ∀ i s, |(if i = 0 then (c j).secant μ else -(c j).secant μ) +
        (c j).Q / (c j).width μ * deriv (φ j i) s| ≤ μ.val (pt2 0 1) - κ := by
    filter_upwards [hpen, hlower] with j hp hn'
    exact ⟨hn'.1, fun i s => ((hp i).2.1 s).2.1.differentiableAt, fun i s => ((hp i).2.1 s).2.2.2⟩
  have hupper := sc_tight_trim_test F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP
    μ hμ c N hn hq hρ
    (fun j => (hscale j).1) φ hκ hdiff (half_pos hε) htest
  let M := R + 1 + 2 * J * lam + J / (q * q) + Z
  have hM : 0 < M := by dsimp only [M]; positivity
  refine sc_tight_all_tails P (fun j ω => U j ω 0)
    (fun j => (ContinuousMap.measurable_eval 0).comp (hUmeas j)) hε (M := M) hM ?_
  filter_upwards [hlower, hpen, hupper, htestPen mode lam hlam hmode, eventually_ge_atTop m]
    with j hj hp hu htp hmj
  let b := c j
  let E := {ω | ∃ i k : ℤ, b.freeKernel μ 0 (N j) ω i k <
    -Z - (|b.startHeight μ i| + |b.endHeight μ (N j) k|) / 4}
  let G := {ω | ((R + 1 + φ j 0 0 + φ j 1 (b.endHeight μ (N j) ⌊b.t * N j⌋) : ℝ) : EReal) <
    b.penalized μ 0 (N j) (φ j) ω 0}
  have he : P E ≤ ENNReal.ofReal (ε / 2) :=
    sc_tight_lower_measure b μ (N j) P hβ.le
      ((hj.2 Z hZ.le).trans (ENNReal.ofReal_le_ofReal hZtail))
  refine (measure_mono_ae (t := E ∪ G) ?_).trans (sc_tight_union_budget hε he hu)
  filter_upwards [hUeq j hmj] with ω hω hbad
  by_contra hb
  have hn' := not_or.mp (show ¬ (ω ∈ E ∨ ω ∈ G) from hb)
  obtain ⟨heq, i, k, hpair⟩ := hω 0
  have hlo (u v : ℤ) := le_of_not_gt (fun hl => hn'.1 ⟨u, v, hl⟩)
  have hlow := b.sc_tight_pair_lower μ (N j) (φ j) ω 0 hlo (a := 1 / 2)
    (fun l s => by linarith only [((hp l).2.1 s).1]) (by norm_num) i k
  rw [hpair, EReal.coe_le_coe_iff] at hlow
  simp only [PiLp.zero_apply, abs_zero, add_zero, mul_zero, sub_zero] at hlow
  have hup : b.penalized μ 0 (N j) (φ j) ω 0 ≤
      ((R + 1 + φ j 0 0 + φ j 1 (b.endHeight μ (N j) ⌊b.t * N j⌋) : ℝ) : EReal) :=
    le_of_not_gt hn'.2
  rw [heq, EReal.coe_le_coe_iff] at hup
  have htest' : φ j 0 0 + φ j 1 (b.endHeight μ (N j) ⌊b.t * N j⌋) ≤
      2 * J * lam + J / b.width μ := by
    cases mode with
    | symm _ => exact htp
    | asymm _ =>
        change φ j 0 0 + φ j 1 (b.endHeight μ (N j) ⌊b.t * N j⌋) ≤
          C * lam + C / b.width μ at htp
        exact htp.trans (by dsimp only [J]; linarith only [mul_nonneg hC.le hlam.le])
  have hdv := div_le_div_of_nonneg_left hJ.le (mul_pos hq hq) (hwidth j)
  have hmass := add_nonneg (abs_nonneg (b.startHeight μ i)) (abs_nonneg (b.endHeight μ (N j) k))
  have hbound : |U j ω 0| ≤ M := by
    dsimp only [M]
    exact abs_le.mpr ⟨by linarith only [hlow, hmass, hR, hZ, mul_nonneg hJ.le hlam.le,
      (div_nonneg hJ.le (mul_nonneg hq.le hq.le))], by linarith only [hup, htest', hdv, hZ]⟩
  exact hbound.not_gt hbad

theorem sc_penalized_window_of_atom_lt_half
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
      | .asymm δ => 0 < δ ∧ 4 * δ < d) :
    ∀ B ε : ℝ, 0 < B → 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop,
      let b := c j
      let φ := b.penalty μ mode lam
      let N₀ := N j
      P {ω | ∃ (z : EuclideanSpace ℝ (Fin 2)) (i k : ℤ),
        |z 0| ≤ B ∧ |z 1| ≤ B ∧
        b.penaltyPair μ 0 N₀ φ ω z i k = b.penalized μ 0 N₀ φ ω z ∧
        (L < |b.startHeight μ i| ∨ L < |b.endHeight μ N₀ k| ∨
          ∃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx N₀ k),
            IsStripWalk 0 N₀ γ ∧ (walkCost ω γ : ℝ≥0∞) = stripTime 0 N₀ ω (vtx 0 i) (vtx N₀ k) ∧
            ∃ q ∈ γ.support, L < |scCoordY b.t (b.width μ) q|)} ≤ ENNReal.ofReal ε := by
  obtain ⟨K, U, _, hU, hLip, htight⟩ :=
    sc_exists_penalized_tight_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
      X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN d hd mode lam hlam hlam₁ hmode
  obtain ⟨C, β, _hC, hβ, hlower⟩ := sc_tight_exists_shortfall_tail
    F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN
  obtain ⟨_, _, _, _, _, _, hpen⟩ :=
    sc_penalty_estimates μ (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ)
      c ht hw d hd mode lam hlam hlam₁ hmode
  intro B ε hB hε
  obtain ⟨M, hM, hMt⟩ := htight (ε / 2 / 2) (half_pos (half_pos hε))
  obtain ⟨Z, hZ, hZtail⟩ := sc_tight_choose_allowance (C := C) hβ (half_pos (half_pos hε))
  let D := M + (K : ℝ) * (2 * B)
  have hD : 0 < D := by dsimp only [D]; positivity
  let R := 4 * (D + Z + B)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hH : 0 < h + 1 := by linarith
  obtain ⟨L, e, n₀, hL, he, _hn₀, hloc⟩ := sc_measure_exists_low_cost_walk_leaves_of_atom_lt_half
    F hexp hatom P hP μ hμ ρ hρ hρ' X₀ (h + 1) hX₀ hH R D (ε / 2) hR hD (half_pos hε)
  have hnorm (z : EuclideanSpace ℝ (Fin 2)) (h₀ : |z 0| ≤ B) (h₁ : |z 1| ≤ B) :
      dist z 0 ≤ 2 * B := by
    rw [dist_zero_right]
    have hsq := EuclideanSpace.real_norm_sq_eq z
    rw [Fin.sum_univ_two] at hsq
    have hh₀ := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
    have hh₁ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at hh₀ hh₁
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    nlinarith only [hsq, hh₀, hh₁, sq_nonneg B]
  refine ⟨max R L, hR.trans_le (le_max_left _ _), ?_⟩
  have hscale := sc_tight_eventually_scale μ c N hh hn hw hN n₀ he
  filter_upwards [hU, hlower, hpen, hscale] with j hUj hlow hp hj
  obtain ⟨hnj, hwj, hNj, hNupper⟩ := hj
  let b := c j
  let φ := b.penalty μ mode lam
  let s := N j
  let E := {ω | ∃ i k : ℤ, b.freeKernel μ 0 s ω i k <
    -Z - (|b.startHeight μ i| + |b.endHeight μ s k|) / 4}
  let G := {ω | M < |U j ω 0|}
  let J := {ω | ∃ i k : ℤ, |b.startHeight μ i| ≤ R ∧ |b.endHeight μ s k| ≤ R ∧
    ∃ γ : (latticeGraph 1).Walk (0 + vtx 0 i) (0 + vtx s k),
      b.reduced μ (0 + vtx 0 i) (0 + vtx s k) (walkCost ω γ : ℝ) ≤ D ∧
      ∃ q ∈ γ.support, (0 : Vertex 1).1 ≤ q.1 ∧ q.1 ≤ (0 : Vertex 1).1 + (s : ℤ) ∧
        L < |scCoordY b.t (b.width μ) (q - 0)|}
  have hE : P E ≤ ENNReal.ofReal (ε / 2 / 2) :=
    sc_tight_lower_measure b μ s P hβ.le ((hlow.2 Z hZ.le).trans (ENNReal.ofReal_le_ofReal hZtail))
  have hJ : P J ≤ ENNReal.ofReal (ε / 2) :=
    hloc b (A j) (x j) hnj (hA j) (hx j).1 (hx j).2 (ht j) (hreg j) (hQ j) hwj 0 s hNj hNupper
  refine (measure_mono_ae (t := (E ∪ G) ∪ J) ?_).trans
    (sc_tight_union_budget hε (sc_tight_union_budget (half_pos hε) hE (hMt j)) hJ)
  filter_upwards [hUj.1] with ω hω hbad
  by_contra hb
  have hn' := not_or.mp (show ¬ (ω ∈ E ∪ G ∨ ω ∈ J) from hb)
  have hEG := not_or.mp (show ¬ (ω ∈ E ∨ ω ∈ G) from hn'.1)
  rcases hbad with ⟨z, i, k, hz₀, hz₁, heq, hfar⟩
  have hfree (u v : ℤ) := le_of_not_gt (fun hl => hEG.1 ⟨u, v, hl⟩)
  have hle : U j ω z ≤ D := by
    have hh' := (hLip j ω).dist_le_mul z 0
    rw [Real.dist_eq] at hh'
    have h₀ : |U j ω 0| ≤ M := le_of_not_gt hEG.2
    have h₁ := (le_abs_self _).trans (hh'.trans
      (mul_le_mul_of_nonneg_left (hnorm z hz₀ hz₁) K.coe_nonneg))
    exact (sub_le_iff_le_add.mp h₁).trans (by
      dsimp only [D]
      linarith only [h₀, le_abs_self (U j ω 0)])
  have hpair := b.sc_tight_pair_lower μ s φ ω z hfree (a := 1 / 2)
    (fun l y => by linarith only [((hp l).2.1 y).1]) (by norm_num) i k
  rw [heq, (hω z).1, EReal.coe_le_coe_iff] at hpair
  have hmass : |b.startHeight μ i| + |b.endHeight μ s k| ≤ R := by
    dsimp only [R]
    linarith only [hpair, hle, hz₀, hz₁]
  have hi := (le_add_of_nonneg_right (abs_nonneg (b.endHeight μ s k))).trans hmass
  have hk := (le_add_of_nonneg_left (abs_nonneg (b.startHeight μ i))).trans hmass
  rcases hfar with ha | ha | ⟨γ, hγ, hcost, y, hy, hfar⟩
  · exact ha.not_ge (hi.trans (le_max_left _ _))
  · exact ha.not_ge (hk.trans (le_max_left _ _))
  · have hcost' : (stripTime 0 s ω (vtx 0 i) (vtx s k)).toReal = (walkCost ω γ : ℝ) := by
      rw [← hcost, ENNReal.coe_toReal]
    have heq' := heq.trans (hω z).1
    rw [b.sc_tight_penaltyPair_eq μ s hNj, hcost', EReal.coe_eq_coe_iff] at heq'
    have hn₀ : 0 ≤ φ 0 (b.startHeight μ i - z 0) :=
      (div_nonneg (abs_nonneg _) (by norm_num)).trans ((hp 0).2.1 _).1
    have hn₁ : 0 ≤ φ 1 (b.endHeight μ s k - z 1) :=
      (div_nonneg (abs_nonneg _) (by norm_num)).trans ((hp 1).2.1 _).1
    have hred : b.reduced μ (vtx 0 i) (vtx s k) (walkCost ω γ : ℝ) ≤ D := by
      linarith only [heq', hle, hn₀, hn₁]
    have hy' := contact_support_inStrip γ hγ (sc_tight_start_inStrip s i) hy
    refine hn'.2 ⟨i, k, hi, hk, γ.copy (zero_add _).symm (zero_add _).symm, ?_, y, ?_, ?_⟩
    · simpa only [zero_add, CurvatureVariance.Infra.Geodesics.walkCost_copy] using hred
    · simpa only [SimpleGraph.Walk.support_copy] using hy
    · simpa only [Prod.fst_zero, zero_add, sub_zero] using
        (show 0 ≤ y.1 ∧ y.1 ≤ (s : ℤ) ∧ L < |scCoordY b.t (b.width μ) y| from
          ⟨hy'.1, hy'.2, (le_max_right R L).trans_lt hfar⟩)

end FPPLattice
