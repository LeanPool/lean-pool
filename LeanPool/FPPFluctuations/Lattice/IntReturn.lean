/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntChain.Event
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPFluctuations.Lattice.IntPinLogic
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.IntLimitAssoc
import LeanPool.FPPFluctuations.Lattice.IntLimitMonge
import LeanPool.FPPFluctuations.Lattice.IntNearDiag
import LeanPool.FPPFluctuations.Lattice.IntSupport.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
Cheap returns along a subsequence when the envelope and intrinsic scale
are comparable, following intrinsic.tex, lines 380–387 and 530–542.
-/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem int_return_cheapEvent_subset {μ : PtNorm 1} {n : ℕ} {t : ℝ} {h : ℚ}
    {η ε : ℝ} (hηε : η ≤ ε) (hq : 0 ≤ scaleR μ n t) :
    intCheapEvent μ n t h ε ⊆ intCheapEvent μ n t h η := by
  intro ω hω
  exact lt_of_lt_of_le hω (sub_le_sub_left (mul_le_mul_of_nonneg_right hηε hq) _)

private theorem int_return_eventually_small_of_no_subseq
    (P : Measure (Config 1)) (μ : PtNorm 1) (n : ℕ → ℕ) (t : ℕ → ℝ)
    (hq : ∀ j, 0 ≤ scaleR μ (n j) (t j))
    (hno : ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℚ, 0 < h ∧ ∃ η : ℝ, 0 < η ∧
      ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n (φ j)) (t (φ j)) h η)) :
    intNoNegative P μ n t := by
  intro h hh ε hε
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  let d := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  have hdtop : d ≠ ∞ := ne_of_lt ((min_le_right δ 1).trans_lt ENNReal.one_lt_top)
  let η := min ε d.toReal
  have hη : 0 < η := lt_min hε (ENNReal.toReal_pos hd.ne' hdtop)
  have hηd : ENNReal.ofReal η ≤ d := by
    rw [← ENNReal.ofReal_toReal hdtop]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  by_contra hlarge
  have hfreq : ∃ᶠ j in atTop, δ < P (intCheapEvent μ (n j) (t j) h ε) := by
    simpa only [Filter.Frequently, not_lt] using hlarge
  obtain ⟨φ, hφ, hφlarge⟩ := extraction_of_frequently_atTop hfreq
  apply hno
  refine ⟨φ, hφ, h, hh, η, hη, Eventually.of_forall fun j => ?_⟩
  exact (hηd.trans ((min_le_left δ 1).trans (hφlarge j).le)).trans
    (measure_mono (int_return_cheapEvent_subset (min_le_left _ _) (hq (φ j))))

private theorem int_return_duration_one (n : ℕ) : intDuration 1 n = n := by
  simp only [intDuration, Rat.cast_one, one_mul, Int.floor_natCast, Int.toNat_natCast]

/-- The statement assumed as `h_int_limit_supporting_slope` in
`int_cheap_subseq_of_envelope_le_of_inputs`. -/
private abbrev IntLimitSupportingSlopeInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ,
      0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (_hatom : Adm F) (P : Measure
      (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ :
      IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K) (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop
      atTop) (_ht : ∀ j, |t j| ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (_hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) (_hneg : intNoNegative P μ n
      t) (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → {h : ℚ // 0 < h} →
      ProbabilityMeasure intEpiSpace) (_hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) = P.map
      (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j)))) (_hlim : ∀ h, Tendsto (fun j
      => Ldisc j h) atTop (𝓝 (L h))), ∃ γ : ℝ, |γ| ≤ 1 ∧ ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace), ∀
      x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z

/-- The statement assumed as `h_int_limit_epi_symmetries` in
`int_cheap_subseq_of_envelope_le_of_inputs`. -/
private abbrev IntLimitEpiSymmetriesInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure
      (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (n N : ℕ → ℕ)
      (t : ℕ → ℝ) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (_hwidth : Tendsto (fun j => scaleR μ (n j)
      (t j) ^ 2) atTop atTop) (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure
      intEpiSpace) (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) = P.map (intNaturalEpi μ (n j) (t
      j) (hq j) (N j))) (_hlim : Tendsto Ldisc atTop (𝓝 L)), (∀ d : ℝ, (L : Measure
      intEpiSpace).map (intTranslateEpi d) = L) ∧ (L : Measure intEpiSpace).map intReverseEpi = L

/-- The statement assumed as `h_int_zero_hits_indep` in
`int_cheap_subseq_of_envelope_le_of_inputs`. -/
private abbrev IntZeroHitsIndepInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ, 0 < b
      ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (_hatom : Adm F) (P : Measure (Config 1))
      [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (K : ℝ) (_hK : 1 ≤ K) (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t
      j| ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (_hcmp : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1
      (n j) (t j) ≤ K * scaleR μ (n j) (t j)) (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ →
      ProbabilityMeasure intEpiSpace) (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) = P.map
      (intNaturalEpi μ (n j) (t j) (hq j) (n j))) (_hlim : Tendsto Ldisc atTop (𝓝 L)) (γ : ℝ) (_hγ
      : |γ| ≤ 1) (_hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace), ∀ x y z : ℝ, intEpiReach E x y z →
      γ * (y - x) ≤ z), ∀ a b c d e f : ℝ, a ≤ b → b < c → c ≤ d → e ≤ f →
          let A := {E : intEpiSpace | intEpiHit E (Icc a b) (Icc e f) γ 0}
          let B := {E : intEpiSpace | intEpiHit E (Icc c d) (Icc e f) γ 0}
          (L : Measure intEpiSpace) (A ∩ B) = (L : Measure intEpiSpace) A * (L : Measure
            intEpiSpace) B

/-- The statement assumed as `h_int_limit_low_cost_chains` in
`int_cheap_subseq_of_envelope_le_of_inputs`. -/
private abbrev IntLimitLowCostChainsInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ,
      0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (_hatom : Adm F) (P : Measure
      (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ :
      IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K) (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop
      atTop) (_ht : ∀ j, |t j| ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (_hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) (L : ProbabilityMeasure
      intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace) (_hmap : ∀ j, (Ldisc j : Measure
      intEpiSpace) = P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j))) (_hlim : Tendsto Ldisc
      atTop (𝓝 L)) (γ : ℝ) (_hγ : |γ| ≤ 1) (_hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace), ∀ x y z :
      ℝ, intEpiReach E x y z → γ * (y - x) ≤ z), ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀
      ≤ k → Even k → ENNReal.ofReal (1 / 2 : ℝ) ≤ Measure.pi (fun _ : Fin k => (L : Measure
      intEpiSpace)) (intEpiChainEvent k γ A D)

/-- The statement assumed as `h_int_fixed_zero_of_chains` in
`int_cheap_subseq_of_envelope_le_of_inputs`. -/
private abbrev IntFixedZeroOfChainsInput : Prop :=
    ∀ (L : ProbabilityMeasure intEpiSpace) (γ : ℝ) (_hsupport : ∀ᵐ E
      ∂(L : Measure intEpiSpace), ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) (_hstat : ∀
      d : ℝ, (L : Measure intEpiSpace).map (intTranslateEpi d) = L) (_hrev : (L : Measure
      intEpiSpace).map intReverseEpi = L) (_hpos : ∀ U V : Set (ℝ × ℝ × ℝ), IsCompact U →
      IsCompact V → (L : Measure intEpiSpace) (intMiss U) * (L : Measure intEpiSpace) (intMiss V)
      ≤ (L : Measure intEpiSpace) (intMiss (U ∪ V))) (_hind : ∀ a b c d e f : ℝ, a ≤ b → b < c → c
      ≤ d → e ≤ f →
          let A := {E : intEpiSpace | intEpiHit E (Icc a b) (Icc e f) γ 0}
          let B := {E : intEpiSpace | intEpiHit E (Icc c d) (Icc e f) γ 0}
          (L : Measure intEpiSpace) (A ∩ B) = (L : Measure intEpiSpace) A * (L : Measure
            intEpiSpace) B) (_hchain : ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Even
            k → ENNReal.ofReal (1 / 2 : ℝ) ≤ Measure.pi (fun _ : Fin k => (L : Measure
            intEpiSpace)) (intEpiChainEvent k γ A D)), ∃ v : ℝ, ∀ᵐ E ∂(L : Measure intEpiSpace), ∀
            x : ℝ, intEpiReach E x (x + v) (γ * v)

/-- The statement assumed as `h_int_limit_point_integrable` in
`int_cheap_subseq_of_envelope_le_of_inputs`. -/
private abbrev IntLimitPointIntegrableInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ,
      0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (_hatom : Adm F) (P : Measure
      (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ :
      IsTimeConstant P μ) (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j|
      ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (K : ℝ) (_hK : 1 ≤ K) (_hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) (L : {h : ℚ // 0 < h} →
      ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure
      intEpiSpace) (_hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) = P.map (intNaturalEpi μ (n
      j) (t j) (hq j) (intDuration h.val (n j)))) (_hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop
      (𝓝 (L h))) (γ : ℝ) (_hsupport : ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace), ∀ x y z : ℝ,
      intEpiReach E x y z → γ * (y - x) ≤ z), ∀ y : ℝ, |y| ≤ 1 →
          let h : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
          (∀ᵐ E ∂(L h : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E 0 y = (z : EReal)) ∧
            Integrable (fun E => (intEpiCost E 0 y).toReal) (L h : Measure intEpiSpace)

/-- The statement assumed as `h_int_pin_of_atom_lt_half` in
`int_cheap_subseq_of_envelope_le_of_inputs`. -/
private abbrev IntPinOfAtomLtHalfInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ, 0
      < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (_hatom : Adm F) (P : Measure (Config
      1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P
      μ), ∃ lam c : ℝ, 0 < lam ∧ 0 < c ∧ ∀ (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j,
      |t j| ≤ 1) → (∀ j, 0 < scaleR μ (n j) (t j)) → ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 → ∀
      r v₀ : ℝ, 0 < r → r < 1 → ∀ (H : ℕ → ℝ), Tendsto H atTop atTop → Tendsto (fun j => H j /
      scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) → (∀ᶠ j in atTop,
          let N := intDuration h (n j)
          let q := scaleR μ (n j) (t j)
          let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
          let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
          ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ → ENNReal.ofReal (0.95 : ℝ) ≤ P {ω |
            Fpin i a ω ∈ Icc ((-(H j) / 4 : ℝ) : EReal) ((H j / 4 : ℝ) : EReal)}) → ∀ᶠ j in atTop,
            c * r * scaleR μ (n j) (t j) ^ 2 ≤ H j ^ 2

/-- The statement assumed as `h_int_return_pin_profile` in
`int_cheap_subseq_of_envelope_le_of_inputs`. -/
private abbrev IntReturnPinProfileInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ, 0 <
      b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (_hatom : Adm F) (P : Measure (Config
      1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P
      μ) (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1) (hq : ∀ j, 0
      < scaleR μ (n j) (t j)) (K : ℝ) (_hK : 1 ≤ K) (_hcmp : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1
      (n j) (t j) ≤ K * scaleR μ (n j) (t j)) (L : {h : ℚ // 0 < h} → ProbabilityMeasure
      intEpiSpace) (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace) (_hmap : ∀ j h,
      (Ldisc j h : Measure intEpiSpace) = P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration
      h.val (n j)))) (_hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))) (γ v σ C r₀ : ℝ)
      (_hγ : |γ| ≤ 1) (_hσ : |σ| = 1) (_hC : 0 < C) (_hr₀ : 0 < r₀) (_hsupport : ∀ h, ∀ᵐ E ∂(L h :
      Measure intEpiSpace), ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) (_hmean : ∀ x r :
      ℝ, 0 < r → r ≤ r₀ →
          let h : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
          let y := x + v + σ * r
          (∀ᵐ E ∂(L h : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E x y = (z : EReal)) ∧
            Integrable (fun E => (intEpiCost E x y).toReal) (L h : Measure intEpiSpace) ∧ (∫ E,
            (intEpiCost E x y).toReal - γ * (y - x) ∂(L h : Measure intEpiSpace)) ≤ C * r), ∃ C₂ :
            ℝ, 0 < C₂ ∧ ∀ lam : ℝ, 0 < lam → ∀ r : ℝ, 0 < r → r < 1 → 6 * r ≤ r₀ → ∃ τ : ℚ, 0 < τ
            ∧ τ < 1 / 4 ∧ ∀ᶠ j in atTop,
          let h : ℚ := 1 + 2 * τ
          let v₀ := v + 4 * σ * r
          let N := intDuration h (n j)
          let q := scaleR μ (n j) (t j)
          let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
          let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
          ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ → ENNReal.ofReal (0.95 : ℝ) ≤ P {ω |
            Fpin i a ω ∈ Icc ((-(C₂ * r * q) : ℝ) : EReal) ((C₂ * r * q : ℝ) : EReal)}

/-- The proof of `int_cheap_subseq_of_envelope_le_of_inputs`, stated with names for its long
hypotheses. -/
private theorem int_cheap_subseq_of_envelope_le_of_inputs_core
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_limit_supporting_slope : IntLimitSupportingSlopeInput Adm)
    (h_int_limit_epi_symmetries : IntLimitEpiSymmetriesInput)
    (h_int_zero_hits_indep : IntZeroHitsIndepInput Adm)
    (h_int_limit_low_cost_chains : IntLimitLowCostChainsInput Adm)
    (h_int_fixed_zero_of_chains : IntFixedZeroOfChainsInput)
    (h_int_limit_point_integrable : IntLimitPointIntegrableInput Adm)
    (h_int_pin_of_atom_lt_half : IntPinOfAtomLtHalfInput Adm)
    (h_int_return_pin_profile : IntReturnPinProfileInput Adm) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) (n : ℕ → ℕ) (t : ℕ → ℝ)
    (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hcmp : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℚ, 0 < h ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ENNReal.ofReal η
      ≤ P (intCheapEvent μ (n (φ j)) (t (φ j)) h η) := by
  by_contra hno
  -- Shift past the finite prefix where the reference length can vanish.
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hn.eventually_ge_atTop 1)
  let n₀ (j : ℕ) := n (j + J)
  let t₀ (j : ℕ) := t (j + J)
  have hshift : StrictMono (fun j : ℕ => j + J) :=
    fun _ _ hab => Nat.add_lt_add_right hab J
  have hn₀ : Tendsto n₀ atTop atTop := hn.comp hshift.tendsto_atTop
  have ht₀ (j : ℕ) : |t₀ j| ≤ 1 := ht (j + J)
  have hq₀ (j : ℕ) : 0 < scaleR μ (n₀ j) (t₀ j) := by
    have hj : 0 < n₀ j := hJ (j + J) (Nat.le_add_left J j)
    exact (scaleR_spec μ (Nat.cast_pos.mpr hj) (t₀ j)).1
  have hneg₀ : intNoNegative P μ n₀ t₀ := by
    apply int_return_eventually_small_of_no_subseq P μ n₀ t₀ (fun j => (hq₀ j).le)
    rintro ⟨ψ, hψ, h, hh, η, hη, hevent⟩
    exact hno ⟨_, hshift.comp hψ, h, hh, η, hη, hevent⟩
  obtain ⟨φ, hφ, L, Ldisc, hmap, hlim⟩ := int_exists_limit_laws P μ n₀ t₀ hq₀
  let n' (j : ℕ) := n₀ (φ j)
  let t' (j : ℕ) := t₀ (φ j)
  let q (j : ℕ) := scaleR μ (n' j) (t' j)
  have hφTop := hφ.tendsto_atTop
  have hn' : Tendsto n' atTop atTop := hn₀.comp hφTop
  have ht' (j : ℕ) : |t' j| ≤ 1 := ht₀ (φ j)
  have hq (j : ℕ) : 0 < q j := hq₀ (φ j)
  have hcmp' : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n' j) (t' j) ≤ K * q j :=
    hφTop.eventually (hshift.tendsto_atTop.eventually hcmp)
  have hneg' : intNoNegative P μ n' t' :=
    fun h hh η hη => (hneg₀ h hh η hη).comp hφTop
  obtain ⟨γ, hγ, hsupport⟩ :=
    h_int_limit_supporting_slope F hexp hatom P hP μ hμ K hK
      n' t' hn' ht' hq hcmp' hneg' L Ldisc hmap hlim
  have hqTop : Tendsto q atTop atTop :=
    (int_support_scale_bounds μ K hK n' t' hn' ht' hcmp').1
  have hwidth : Tendsto (fun j => q j ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hqTop
  -- The diagonal argument uses the limiting law at unit duration.
  let one : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
  have hmap₁ (j : ℕ) : (Ldisc j one : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n' j) (t' j) (hq j) (n' j)) := by
    simpa only [one, int_return_duration_one] using hmap j one
  obtain ⟨hstat, hrev⟩ := h_int_limit_epi_symmetries F P hP μ n' n' t'
    hq hwidth (L one) (fun j => Ldisc j one) hmap₁ (hlim one)
  have hpos := int_limit_compact_misses_pos_assoc F P hP μ n' n' t'
    hq (L one) (fun j => Ldisc j one) hmap₁ (hlim one)
  have hind := h_int_zero_hits_indep F hexp hatom P hP μ hμ K hK
    n' t' hn' ht' hq hcmp' (L one) (fun j => Ldisc j one) hmap₁ (hlim one)
    γ hγ (hsupport one)
  have hchain := h_int_limit_low_cost_chains F hexp hatom P hP μ hμ K hK
    n' t' hn' ht' hq hcmp' (L one) (fun j => Ldisc j one) hmap₁ (hlim one)
    γ hγ (hsupport one)
  obtain ⟨v, hdiag⟩ :=
    h_int_fixed_zero_of_chains (L one) γ (hsupport one) hstat hrev hpos hind hchain
  have hmonge := int_limit_epiMonge P μ n' t' hq (L one) (fun j => Ldisc j one)
    hmap₁ (hlim one) γ (hsupport one)
  have htests := h_int_limit_point_integrable F hexp hatom P hP μ hμ
    n' t' hn' ht' hq K hK hcmp' L Ldisc hmap hlim γ hsupport
  obtain ⟨σ, C, r₀, hσ, hC, hr₀, hmean⟩ :=
    int_mean_near_zero_diagonal (L one) γ v (hsupport one) hdiag hmonge hstat (by
      intro y hy
      apply htests y
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl <;> norm_num)
  obtain ⟨lam, c, hlam, hc, hpin⟩ := h_int_pin_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨C₂, hC₂, hprofile⟩ := h_int_return_pin_profile F hexp hatom P hP μ hμ
    n' t' hn' ht' hq K hK hcmp' L Ldisc hmap hlim γ v σ C r₀ hγ hσ hC hr₀
    hsupport hmean
  -- The radius is chosen after both constants in the pinning estimates.
  let r := min (1 / 2) (min (r₀ / 6) (c / (32 * C₂ ^ 2)))
  have hr : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hr₁ : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hrr₀ : 6 * r ≤ r₀ := by
    have hrle : r ≤ r₀ / 6 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hrle]
  have hrsmall : 16 * C₂ ^ 2 * r < c := by
    have hrle : r ≤ c / (32 * C₂ ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    have hden : 0 < 32 * C₂ ^ 2 := by positivity
    have hle := (le_div_iff₀ hden).mp hrle
    nlinarith only [hle, hc]
  obtain ⟨τ, hτ, hτ₄, hbox⟩ := hprofile lam hlam r hr hr₁ hrr₀
  let h : ℚ := 1 + 2 * τ
  let H (j : ℕ) := 4 * C₂ * r * q j
  have hH : Tendsto H atTop atTop :=
    hqTop.const_mul_atTop (by positivity)
  have hHratio : Tendsto (fun j => H j / q j ^ 2) atTop (𝓝 0) := by
    have heq (j : ℕ) : H j / q j ^ 2 = (4 * C₂ * r) / q j := by
      dsimp only [H]
      rw [pow_two, mul_div_mul_right _ _ (hq j).ne']
    simp only [heq, div_eq_mul_inv]
    simpa only [Pi.inv_apply, mul_zero] using hqTop.inv_tendsto_atTop.const_mul (4 * C₂ * r)
  have hb₁ : 1 ≤ h := by dsimp [h]; linarith only [hτ]
  have hb₂ : h ≤ 2 := by dsimp [h]; linarith only [hτ₄]
  have hcon := hpin n' t' hn' ht' hq h hb₁ hb₂ γ hγ r (v + 4 * σ * r)
    hr hr₁ H hH hHratio (by
      have hquarter (j : ℕ) : H j / 4 = C₂ * r * q j := by
        dsimp [H]
        ring
      filter_upwards [hbox] with j hj
      dsimp only
      rw [neg_div, hquarter]
      exact hj)
  obtain ⟨j, hj⟩ := hcon.exists
  have hj' : c * r * q j ^ 2 ≤ H j ^ 2 := hj
  have hcancel : c * r ≤ 16 * C₂ ^ 2 * r ^ 2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (hq j))
    calc
      c * r * q j ^ 2 ≤ H j ^ 2 := hj'
      _ = (16 * C₂ ^ 2 * r ^ 2) * q j ^ 2 := by dsimp [H]; ring
  have hc' : c ≤ 16 * C₂ ^ 2 * r := by
    apply le_of_mul_le_mul_right _ hr
    simpa only [mul_assoc, ← pow_two] using hcancel
  exact (not_le_of_gt hrsmall) hc'

/-- A cheap return subsequence from the conditional intrinsic limit and pinning inputs. -/
theorem int_cheap_subseq_of_envelope_le_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_limit_supporting_slope : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ,
      0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (_hatom : Adm F) (P : Measure
      (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ :
      IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K) (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop
      atTop) (_ht : ∀ j, |t j| ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (_hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) (_hneg : intNoNegative P μ n
      t) (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → {h : ℚ // 0 < h} →
      ProbabilityMeasure intEpiSpace) (_hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) = P.map
      (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j)))) (_hlim : ∀ h, Tendsto (fun j
      => Ldisc j h) atTop (𝓝 (L h))), ∃ γ : ℝ, |γ| ≤ 1 ∧ ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace), ∀
      x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (h_int_limit_epi_symmetries : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure
      (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (n N : ℕ → ℕ)
      (t : ℕ → ℝ) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (_hwidth : Tendsto (fun j => scaleR μ (n j)
      (t j) ^ 2) atTop atTop) (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure
      intEpiSpace) (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) = P.map (intNaturalEpi μ (n j) (t
      j) (hq j) (N j))) (_hlim : Tendsto Ldisc atTop (𝓝 L)), (∀ d : ℝ, (L : Measure
      intEpiSpace).map (intTranslateEpi d) = L) ∧ (L : Measure intEpiSpace).map intReverseEpi = L)
    (h_int_zero_hits_indep : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ, 0 < b
      ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (_hatom : Adm F) (P : Measure (Config 1))
      [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (K : ℝ) (_hK : 1 ≤ K) (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t
      j| ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (_hcmp : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1
      (n j) (t j) ≤ K * scaleR μ (n j) (t j)) (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ →
      ProbabilityMeasure intEpiSpace) (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) = P.map
      (intNaturalEpi μ (n j) (t j) (hq j) (n j))) (_hlim : Tendsto Ldisc atTop (𝓝 L)) (γ : ℝ) (_hγ
      : |γ| ≤ 1) (_hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace), ∀ x y z : ℝ, intEpiReach E x y z →
      γ * (y - x) ≤ z), ∀ a b c d e f : ℝ, a ≤ b → b < c → c ≤ d → e ≤ f →
          let A := {E : intEpiSpace | intEpiHit E (Icc a b) (Icc e f) γ 0}
          let B := {E : intEpiSpace | intEpiHit E (Icc c d) (Icc e f) γ 0}
          (L : Measure intEpiSpace) (A ∩ B) = (L : Measure intEpiSpace) A * (L : Measure
            intEpiSpace) B)
    (h_int_limit_low_cost_chains : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ,
      0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (_hatom : Adm F) (P : Measure
      (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ :
      IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K) (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop
      atTop) (_ht : ∀ j, |t j| ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (_hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) (L : ProbabilityMeasure
      intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace) (_hmap : ∀ j, (Ldisc j : Measure
      intEpiSpace) = P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j))) (_hlim : Tendsto Ldisc
      atTop (𝓝 L)) (γ : ℝ) (_hγ : |γ| ≤ 1) (_hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace), ∀ x y z :
      ℝ, intEpiReach E x y z → γ * (y - x) ≤ z), ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀
      ≤ k → Even k → ENNReal.ofReal (1 / 2 : ℝ) ≤ Measure.pi (fun _ : Fin k => (L : Measure
      intEpiSpace)) (intEpiChainEvent k γ A D))
    (h_int_fixed_zero_of_chains : ∀ (L : ProbabilityMeasure intEpiSpace) (γ : ℝ) (_hsupport : ∀ᵐ E
      ∂(L : Measure intEpiSpace), ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) (_hstat : ∀
      d : ℝ, (L : Measure intEpiSpace).map (intTranslateEpi d) = L) (_hrev : (L : Measure
      intEpiSpace).map intReverseEpi = L) (_hpos : ∀ U V : Set (ℝ × ℝ × ℝ), IsCompact U →
      IsCompact V → (L : Measure intEpiSpace) (intMiss U) * (L : Measure intEpiSpace) (intMiss V)
      ≤ (L : Measure intEpiSpace) (intMiss (U ∪ V))) (_hind : ∀ a b c d e f : ℝ, a ≤ b → b < c → c
      ≤ d → e ≤ f →
          let A := {E : intEpiSpace | intEpiHit E (Icc a b) (Icc e f) γ 0}
          let B := {E : intEpiSpace | intEpiHit E (Icc c d) (Icc e f) γ 0}
          (L : Measure intEpiSpace) (A ∩ B) = (L : Measure intEpiSpace) A * (L : Measure
            intEpiSpace) B) (_hchain : ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Even
            k → ENNReal.ofReal (1 / 2 : ℝ) ≤ Measure.pi (fun _ : Fin k => (L : Measure
            intEpiSpace)) (intEpiChainEvent k γ A D)), ∃ v : ℝ, ∀ᵐ E ∂(L : Measure intEpiSpace), ∀
            x : ℝ, intEpiReach E x (x + v) (γ * v))
    (h_int_limit_point_integrable : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ,
      0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (_hatom : Adm F) (P : Measure
      (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ :
      IsTimeConstant P μ) (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j|
      ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (K : ℝ) (_hK : 1 ≤ K) (_hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) (L : {h : ℚ // 0 < h} →
      ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure
      intEpiSpace) (_hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) = P.map (intNaturalEpi μ (n
      j) (t j) (hq j) (intDuration h.val (n j)))) (_hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop
      (𝓝 (L h))) (γ : ℝ) (_hsupport : ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace), ∀ x y z : ℝ,
      intEpiReach E x y z → γ * (y - x) ≤ z), ∀ y : ℝ, |y| ≤ 1 →
          let h : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
          (∀ᵐ E ∂(L h : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E 0 y = (z : EReal)) ∧
            Integrable (fun E => (intEpiCost E 0 y).toReal) (L h : Measure intEpiSpace))
    (h_int_pin_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ, 0
      < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (_hatom : Adm F) (P : Measure (Config
      1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P
      μ), ∃ lam c : ℝ, 0 < lam ∧ 0 < c ∧ ∀ (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j,
      |t j| ≤ 1) → (∀ j, 0 < scaleR μ (n j) (t j)) → ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 → ∀
      r v₀ : ℝ, 0 < r → r < 1 → ∀ (H : ℕ → ℝ), Tendsto H atTop atTop → Tendsto (fun j => H j /
      scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) → (∀ᶠ j in atTop,
          let N := intDuration h (n j)
          let q := scaleR μ (n j) (t j)
          let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
          let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
          ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ → ENNReal.ofReal (0.95 : ℝ) ≤ P {ω |
            Fpin i a ω ∈ Icc ((-(H j) / 4 : ℝ) : EReal) ((H j / 4 : ℝ) : EReal)}) → ∀ᶠ j in atTop,
            c * r * scaleR μ (n j) (t j) ^ 2 ≤ H j ^ 2)
    (h_int_return_pin_profile : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hexp : ∃ b : ℝ, 0 <
      b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (_hatom : Adm F) (P : Measure (Config
      1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P
      μ) (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1) (hq : ∀ j, 0
      < scaleR μ (n j) (t j)) (K : ℝ) (_hK : 1 ≤ K) (_hcmp : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1
      (n j) (t j) ≤ K * scaleR μ (n j) (t j)) (L : {h : ℚ // 0 < h} → ProbabilityMeasure
      intEpiSpace) (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace) (_hmap : ∀ j h,
      (Ldisc j h : Measure intEpiSpace) = P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration
      h.val (n j)))) (_hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))) (γ v σ C r₀ : ℝ)
      (_hγ : |γ| ≤ 1) (_hσ : |σ| = 1) (_hC : 0 < C) (_hr₀ : 0 < r₀) (_hsupport : ∀ h, ∀ᵐ E ∂(L h :
      Measure intEpiSpace), ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) (_hmean : ∀ x r :
      ℝ, 0 < r → r ≤ r₀ →
          let h : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
          let y := x + v + σ * r
          (∀ᵐ E ∂(L h : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E x y = (z : EReal)) ∧
            Integrable (fun E => (intEpiCost E x y).toReal) (L h : Measure intEpiSpace) ∧ (∫ E,
            (intEpiCost E x y).toReal - γ * (y - x) ∂(L h : Measure intEpiSpace)) ≤ C * r), ∃ C₂ :
            ℝ, 0 < C₂ ∧ ∀ lam : ℝ, 0 < lam → ∀ r : ℝ, 0 < r → r < 1 → 6 * r ≤ r₀ → ∃ τ : ℚ, 0 < τ
            ∧ τ < 1 / 4 ∧ ∀ᶠ j in atTop,
          let h : ℚ := 1 + 2 * τ
          let v₀ := v + 4 * σ * r
          let N := intDuration h (n j)
          let q := scaleR μ (n j) (t j)
          let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
          let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
          ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ → ENNReal.ofReal (0.95 : ℝ) ≤ P {ω |
            Fpin i a ω ∈ Icc ((-(C₂ * r * q) : ℝ) : EReal) ((C₂ * r * q : ℝ) : EReal)})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hcmp : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℚ, 0 < h ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ENNReal.ofReal η
      ≤ P (intCheapEvent μ (n (φ j)) (t (φ j)) h η) :=
  int_cheap_subseq_of_envelope_le_of_inputs_core h_int_limit_supporting_slope
    h_int_limit_epi_symmetries h_int_zero_hits_indep h_int_limit_low_cost_chains
    h_int_fixed_zero_of_chains h_int_limit_point_integrable h_int_pin_of_atom_lt_half
    h_int_return_pin_profile F hexp hatom P hP μ hμ K hK n t hn ht hcmp

end FPPLattice
