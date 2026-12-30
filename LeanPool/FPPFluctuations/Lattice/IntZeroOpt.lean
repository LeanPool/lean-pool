/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Values
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Tails
import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Measurable
import LeanPool.FPPFluctuations.Lattice.IntEpiProps
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Optimizer localization for the near-zero tests in `intrinsic.tex`, lines 436–438.

The free-cell deficit bound makes bounded-cost finite triples compact with high
probability. A minimizing triple then gives a simple strip geodesic at the
same two grid coordinates. The weak limit rules out negative sample costs
and, in the compact window, small costs with an entrance separated from `I`.
-/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

private theorem int_zero_opt_incidence_closed :
    IsClosed {a : intEpiSpace × (ℝ × ℝ × ℝ) |
      intEpiReach a.1 a.2.1 a.2.2.1 a.2.2.2} :=
  int_isClosed_epiIncidence.preimage (continuous_fst.prodMk
    (OnePoint.continuous_coe.comp continuous_snd))

private theorem int_zero_opt_window_closed (W : Set (ℝ × ℝ × ℝ)) (hW : IsCompact W) :
    IsClosed {E : intEpiSpace | ∃ p ∈ W, intEpiReach E p.1 p.2.1 p.2.2} := by
  let : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let S : Set (intEpiSpace × W) := {a | intEpiReach a.1 a.2.val.1 a.2.val.2.1 a.2.val.2.2}
  have hS : IsClosed S := int_zero_opt_incidence_closed.preimage
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have heq : Prod.fst '' S = {E : intEpiSpace | ∃ p ∈ W, intEpiReach E p.1 p.2.1 p.2.2} := by
    ext E
    constructor
    · rintro ⟨⟨E, p⟩, hp, rfl⟩
      exact ⟨p, p.property, hp⟩
    · rintro ⟨p, hp, hr⟩
      exact ⟨(E, ⟨p, hp⟩), hr, rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace S hS

private theorem int_zero_opt_mem_box {p : ℝ × ℝ × ℝ} {D : ℝ}
    (h : intZeroSoftSize p ≤ D) :
    p ∈ Icc (-D) D ×ˢ (Icc (-D) D ×ˢ Icc (-D) D) := by
  unfold intZeroSoftSize at h
  exact ⟨abs_le.mp (by linarith only [h, abs_nonneg p.2.1, abs_nonneg p.2.2]),
    abs_le.mp (by linarith only [h, abs_nonneg p.1, abs_nonneg p.2.2]),
    abs_le.mp (by linarith only [h, abs_nonneg p.1, abs_nonneg p.2.1])⟩

private theorem int_zero_opt_attain_restricted (E : intEpiSpace)
    (c : ℝ × ℝ × ℝ → ℝ) (hc : Continuous c) (D R : ℝ)
    (hco : intZeroSoftCoercive E c D) (e : ℝ → ℝ) (he : Continuous e)
    (B : ℝ) (hB : ∀ x, |x| ≤ R → |e x| ≤ B)
    (a : ℝ) (ha : intZeroSoftRestricted E c R e < (a : EReal)) :
    ∃ p : ℝ × ℝ × ℝ, intEpiReach E p.1 p.2.1 p.2.2 ∧ |p.1| ≤ R ∧
      ((c p + e p.1 : ℝ) : EReal) = intZeroSoftRestricted E c R e := by
  let f (p : ℝ × ℝ × ℝ) := c p + e p.1
  have hf : Continuous f := hc.add (he.comp continuous_fst)
  -- Only triples with objective at most a can improve a strict sublevel witness.
  let A := {p : ℝ × ℝ × ℝ | (intEpiReach E p.1 p.2.1 p.2.2 ∧ |p.1| ≤ R) ∧ f p ≤ a}
  have hA : IsClosed A :=
    ((int_zero_opt_incidence_closed.preimage (continuous_const.prodMk continuous_id)).inter
      (isClosed_le continuous_fst.abs continuous_const)).inter
        (isClosed_le hf continuous_const)
  have hcA : IsCompact A := by
    let M := a + B + D
    have hK : IsCompact (Icc (-M) M ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    refine hK.of_isClosed_subset hA ?_
    intro p hp
    apply int_zero_opt_mem_box (D := a + B + D)
    have h₁ := hco p hp.1.1
    have h₂ := (abs_le.mp (hB _ hp.1.2)).1
    have h₃ : c p + e p.1 ≤ a := hp.2
    linarith only [h₁, h₂, h₃]
  have hne : A.Nonempty := by
    rw [intZeroSoftRestricted, sInf_lt_iff] at ha
    obtain ⟨_, ⟨p, hp, hR, rfl⟩, hp'⟩ := ha
    exact ⟨p, ⟨hp, hR⟩, (EReal.coe_lt_coe_iff.mp hp').le⟩
  obtain ⟨p, hp, hmin⟩ := hcA.exists_isMinOn hne hf.continuousOn
  refine ⟨p, hp.1.1, hp.1.2, le_antisymm ?_ ?_⟩
  · apply le_sInf
    rintro _ ⟨r, hr, hrR, rfl⟩
    apply EReal.coe_le_coe_iff.mpr
    by_cases h : f r ≤ a
    · exact isMinOn_iff.mp hmin r ⟨⟨hr, hrR⟩, h⟩
    · exact hp.2.trans (le_of_not_ge h)
  · exact sInf_le ⟨p, hp.1.1, hp.1.2, rfl⟩

private theorem int_zero_opt_same_pair (μ : PtNorm 1) (m : ℕ+) (t γ ξ M : ℝ)
    (positive : Bool) (I Y : Set ℝ) (hI : I.Nonempty) (hY : Y.Nonempty)
    (hq : 0 < scaleR μ (m : ℕ) t) (ω : Config 1)
    (hgeo : ∀ i j : ℤ, ∃ p : (latticeGraph 1).Walk (vtx 0 i) (vtx (m : ℕ) j),
      IsStripWalk 0 (m : ℕ) p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime 0 (m : ℕ) ω (vtx 0 i) (vtx (m : ℕ) j))
    (r : ℝ × ℝ × ℝ)
    (hr : intEpiReach (intNaturalEpi μ (m : ℕ) t hq (m : ℕ) ω) r.1 r.2.1 r.2.2)
    (hR : |r.1| ≤ (intNomeetCutoff m ξ : ℝ) / scaleR μ (m : ℕ) t ^ 2)
    (hscore : let q := scaleR μ (m : ℕ) t
      let e := if positive then intNomeetPerturbation m else -intNomeetPerturbation m
      ((intZeroSoftCost I Y γ M r + e * q * r.1 : ℝ) : EReal) =
        intZeroSoftSample μ m t γ ξ M positive I Y hI hY hq ω) :
    let q := scaleR μ (m : ℕ) t
    let N := intNomeetLength m 1
    let e := if positive then intNomeetPerturbation m else -intNomeetPerturbation m
    ∃ i j : ℤ, ∃ p : (latticeGraph 1).Walk (vtx 0 i) (vtx N j),
      |i| ≤ (intNomeetCutoff m ξ : ℤ) ∧ intSpace t (q ^ 2) (sq_pos_of_pos hq) 0 i = r.1 ∧
      p.IsPath ∧ IsStripWalk 0 N p ∧
      (intSoftPathCost μ t (intNomeetTilt μ m t γ) q (q ^ 2) M e hq
        (sq_pos_of_pos hq) N I Y hI hY ω p : EReal) =
        intZeroSoftSample μ m t γ ξ M positive I Y hI hY hq ω := by
  let n : ℕ := m
  let q := scaleR μ n t
  let w := q ^ 2
  let hw := sq_pos_of_pos hq
  let e := if positive then intNomeetPerturbation m else -intNomeetPerturbation m
  let b := symmSecant μ t (w / n)
  have hlen : intNomeetLength m 1 = n := by
    simp only [intNomeetLength, one_mul, Nat.floor_natCast, n]
  dsimp only at hscore ⊢
  rw [hlen]
  obtain ⟨i, j, hx, hy, hz, htime⟩ :=
    (int_gridEpi_reach_iff μ t b q w hq hw 0 n ω _ _ _).1 hr
  dsimp only at hx hy hz htime
  have hcut : |i| ≤ (intNomeetCutoff m ξ : ℤ) := by
    rw [hx] at hR
    change |intSpace t w hw 0 i| ≤ (intNomeetCutoff m ξ : ℝ) / w at hR
    simp only [intSpace, scCoordY, vtx, Int.cast_zero, mul_zero, sub_zero, abs_div,
      ← Int.cast_abs] at hR
    rw [abs_of_pos (show 0 < w from hw), div_le_div_iff_of_pos_right hw] at hR
    exact_mod_cast hR
  obtain ⟨p, hp, hp', hcost⟩ := hgeo i j
  -- The strip geodesic can only lower the score at the same two coordinates.
  refine ⟨i, j, p, hcut, hx.symm, hp', hp, le_antisymm ?_ ?_⟩
  · rw [← hscore]
    apply EReal.coe_le_coe_iff.mpr
    have hd : vtx (n : ℤ) j - vtx 0 i = vtx n (j - i) :=
      Prod.ext (sub_zero _) (by funext k; rfl)
    rw [hd] at hz htime
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcost.trans_le htime)
    change (walkCost ω p : ℝ) ≤ _ at hreal
    rw [ENNReal.toReal_ofReal hz] at hreal
    have hrepr :
        ((walkCost ω p : ℝ) - scLinear μ t (intNomeetTilt μ m t γ) (vtx n (j - i)) +
          q * M * (Metric.infDist (intSpace t w hw 0 i) I +
            Metric.infDist (intSpace t w hw n j) Y) + e * i) / q =
        intZeroSoftCost I Y γ M
          (intSpace t w hw 0 i, intSpace t w hw n j,
            ((walkCost ω p : ℝ) - scLinear μ t b (vtx n (j - i))) / q) +
          e * q * intSpace t w hw 0 i := by
      dsimp only [intZeroSoftCost, intNomeetTilt, intSpace, scLinear, scCoordY, vtx,
        w, b, q, n, Int.cast_sub, Int.cast_natCast, Int.cast_zero, mul_zero, sub_zero]
      field_simp [hq.ne']
      rw [Int.cast_sub]
      ring
    change _ ≤ intZeroSoftCost I Y γ M r + e * q * r.1
    rw [intSoftPathCost, hrepr]
    have hbottom := (div_le_iff₀ hq).2
      (show (walkCost ω p : ℝ) - scLinear μ t b (vtx n (j - i)) ≤ r.2.2 * q by
        linarith only [hreal])
    dsimp only [intZeroSoftCost]
    rw [← hx, ← hy]
    linarith only [hbottom]
  · unfold intZeroSoftSample
    rw [hlen, intSoftMinimum_eq_iInf_intSoftPathCost]
    exact iInf_le_of_le i (iInf_le_of_le hcut (iInf_le_of_le j
      (iInf_le_of_le p (iInf_le _ hp))))

private theorem int_zero_opt_negative_limsup (P : Measure (Config 1))
    (L : ProbabilityMeasure intEpiSpace)
    (I Y : Set ℝ) (hneI : I.Nonempty) (hneY : Y.Nonempty) (γ M : ℝ) (hM : 0 ≤ M)
    (hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (U : ℕ → Config 1 → EReal × EReal) (hU : ∀ j, Measurable (U j))
    (V : ProbabilityMeasure (EReal × EReal)) (Vdisc : ℕ → ProbabilityMeasure (EReal × EReal))
    (hV : (V : Measure (EReal × EReal)) = (L : Measure intEpiSpace).map
      (fun E => (intZeroSoftValue E I Y hneI hneY γ M, intZeroSoftValue E I Y hneI hneY γ M)))
    (hVdisc : ∀ j, (Vdisc j : Measure (EReal × EReal)) = P.map (U j))
    (hlim : Tendsto Vdisc atTop (𝓝 V)) (positive : Bool) (δ : ℝ) (hδ : 0 < δ) :
    Filter.limsup (fun j => P {ω | (if positive then (U j ω).1 else (U j ω).2) <
      ((-δ : ℝ) : EReal)}) atTop ≤ 0 := by
  let f (z : EReal × EReal) := if positive then z.1 else z.2
  have hf : Continuous f := by
    cases positive
    · exact continuous_snd
    · exact continuous_fst
  let C := f ⁻¹' Iic ((-δ : ℝ) : EReal)
  have hC : IsClosed C := isClosed_Iic.preimage hf
  let v (E : intEpiSpace) :=
    (intZeroSoftValue E I Y hneI hneY γ M, intZeroSoftValue E I Y hneI hneY γ M)
  have hv : Measurable v := (int_zero_softValue_measurable I Y hneI hneY γ M).prodMk
    (int_zero_softValue_measurable I Y hneI hneY γ M)
  have hnull : (V : Measure (EReal × EReal)) C = 0 := by
    rw [hV, Measure.map_apply hv hC.measurableSet]
    have hae : ∀ᵐ E ∂(L : Measure intEpiSpace), ¬ E ∈ v ⁻¹' C := by
      filter_upwards [hsupport] with E hE
      have hval : 0 ≤ intZeroSoftValue E I Y hneI hneY γ M := by
        apply le_sInf
        rintro _ ⟨x, y, z, hr, rfl⟩
        rw [← EReal.coe_zero]
        exact EReal.coe_le_coe_iff.mpr (add_nonneg (sub_nonneg.mpr (hE x y z hr))
          (mul_nonneg hM (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)))
      intro hmem
      have hle : intZeroSoftValue E I Y hneI hneY γ M ≤ ((-δ : ℝ) : EReal) := by
        change f (v E) ≤ _ at hmem
        cases positive <;> exact hmem
      have hnδ : ((-δ : ℝ) : EReal) < 0 := by
        rw [← EReal.coe_zero]
        exact EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hδ)
      exact hnδ.not_ge (hval.trans hle)
    exact measure_eq_zero_iff_ae_notMem.mpr hae
  calc
    _ ≤ Filter.limsup (fun j => (Vdisc j : Measure (EReal × EReal)) C) atTop := by
      refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
      exact Eventually.of_forall fun j => by
        rw [hVdisc, Measure.map_apply (hU j) hC.measurableSet]
        exact measure_mono fun ω (hω : f (U j ω) < _) => hω.le
    _ ≤ 0 := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hC).trans_eq hnull


/-- The statement assumed as `h_int_cell_deficit` in `int_zero_soft_optimizer_error_of_inputs`. -/
private abbrev IntCellDeficitInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
        ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
        ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
        scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
          let p := symmSecant μ t (w / n)
          P {ω | ∃ x y : Vertex 1,
            x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
            intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
            intFreeCost μ t p q hq ω x y <
              c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
            ENNReal.ofReal (A * Real.exp (-(b * v ^ θ)))

/-- The statement assumed as `h_int_zero_soft_samples_converge` in
`int_zero_soft_optimizer_error_of_inputs`. -/
private abbrev IntZeroSoftSamplesConvergeInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (hq : ∀ j, 0 < scaleR μ (n j) (t j))
      (K : ℝ) (_hK : 1 ≤ K)
      (_hcmp : ∀ᶠ j in atTop,
        envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
      (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
      (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
        P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
      (_hlim : Tendsto Ldisc atTop (𝓝 L))
      (γ : ℝ) (_hγ : |γ| ≤ 1)
      (_hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
        ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
      (M ξ : ℝ) (_hM : 10 ≤ M) (_hξ : 0 < ξ) (_hξ' : ξ ≤ 1 / 6)
      (hnpos : ∀ j, 0 < n j)
      (_hcutoff : Tendsto (fun j =>
        (intNomeetCutoff (⟨n j, hnpos j⟩ : ℕ+) ξ : ℝ) / scaleR μ (n j) (t j) ^ 2)
        atTop atTop)
      (I J Y : Set ℝ) (_hI : IsCompact I) (_hJ : IsCompact J) (_hY : IsCompact Y)
      (hneI : I.Nonempty) (hneJ : J.Nonempty) (hneY : Y.Nonempty),
      ∃ (V : ProbabilityMeasure (EReal × EReal)) (Vdisc : ℕ → ProbabilityMeasure (EReal × EReal)),
        (V : Measure (EReal × EReal)) = (L : Measure intEpiSpace).map
          (fun E => (intZeroSoftValue E I Y hneI hneY γ M, intZeroSoftValue E J Y hneJ hneY γ M)) ∧
        (∀ j, (Vdisc j : Measure (EReal × EReal)) = P.map (fun ω =>
          (intZeroSoftSample μ ⟨n j, hnpos j⟩ (t j) γ ξ M true I Y hneI hneY (hq j) ω,
           intZeroSoftSample μ ⟨n j, hnpos j⟩ (t j) γ ξ M false J Y hneJ hneY (hq j) ω))) ∧
        Tendsto Vdisc atTop (𝓝 V)

/-- The proof of `int_zero_soft_optimizer_error_of_inputs`, stated with names for its long
hypotheses. -/
private theorem int_zero_soft_optimizer_error_of_inputs_core
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F) (h_int_cell_deficit : IntCellDeficitInput Adm)
    (h_int_zero_soft_samples_converge : IntZeroSoftSamplesConvergeInput Adm) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (ht : ∀ j, |t j| ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j))) (hlim : Tendsto Ldisc atTop (𝓝 L)) (γ : ℝ)
    (hγ : |γ| ≤ 1)
    (hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) (M ξ : ℝ) (hM : 10 ≤ M) (hξ : 0 < ξ)
    (hξ' : ξ ≤ 1 / 6) (hnpos : ∀ j, 0 < n j)
    (hcutoff : Tendsto (fun j =>
      (intNomeetCutoff (⟨n j, hnpos j⟩ : ℕ+) ξ : ℝ) / scaleR μ (n j) (t j) ^ 2)
      atTop atTop) (I Y : Set ℝ) (hI : IsCompact I) (hY : IsCompact Y) (hneI : I.Nonempty)
    (hneY : Y.Nonempty) (positive : Bool) (g : ℝ) (hg : 0 < g) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      Filter.limsup (fun j =>
        let m : ℕ+ := ⟨n j, hnpos j⟩
        let q := scaleR μ (n j) (t j)
        let w := q ^ 2
        let hw := sq_pos_of_pos (hq j)
        let b := intNomeetTilt μ m (t j) γ
        let N := intNomeetLength m 1
        let e := if positive then intNomeetPerturbation m else -intNomeetPerturbation m
        P {ω |
          let f := intZeroSoftSample μ m (t j) γ ξ M positive I Y hneI hneY (hq j) ω
          f < (δ : EReal) ∧ (f < ((-δ : ℝ) : EReal) ∨
            ¬ ∃ (i y : ℤ) (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N y)),
              |i| ≤ (intNomeetCutoff m ξ : ℤ) ∧
              Metric.infDist (intSpace (t j) w hw 0 i) I < g / 8 ∧
              p.IsPath ∧ IsStripWalk 0 N p ∧
              (intSoftPathCost μ (t j) b q w M e (hq j) hw N I Y hneI hneY ω p : EReal) = f)})
        atTop ≤ ENNReal.ofReal ε := by
  let q (j : ℕ) := scaleR μ (n j) (t j)
  let m (j : ℕ) : ℕ+ := ⟨n j, hnpos j⟩
  let E (j : ℕ) := intNaturalEpi μ (n j) (t j) (hq j) (n j)
  let c := intZeroSoftCost I Y γ M
  let e (j : ℕ) (x : ℝ) :=
    (if positive then intNomeetPerturbation (m j) else -intNomeetPerturbation (m j)) * q j * x
  let R (j : ℕ) := (intNomeetCutoff (m j) ξ : ℝ) / q j ^ 2
  let S (sign : Bool) (j : ℕ) := intZeroSoftSample μ (m j) (t j) γ ξ M sign I Y hneI hneY (hq j)
  have hc : Continuous c := int_zero_softCost_continuous I Y γ M
  have hm₀ : 0 ≤ M := by linarith only [hM]
  have hE (j : ℕ) : Measurable (E j) :=
    int_measurable_gridEpi μ (t j) _ _ _ (hq j) (sq_pos_of_pos (hq j)) 0 (n j)
  have hU (j : ℕ) : Measurable (fun ω => (S true j ω, S false j ω)) :=
    (int_zero_softSample_measurable μ (m j) (t j) γ ξ M true I Y hneI hneY (hq j)).prodMk
      (int_zero_softSample_measurable μ (m j) (t j) γ ξ M false I Y hneI hneY (hq j))
  have hneg (δ : ℝ) (hδ : 0 < δ) :
      Filter.limsup (fun j => P {ω | S positive j ω < ((-δ : ℝ) : EReal)}) atTop ≤ 0 := by
    obtain ⟨V, Vdisc, hV, hVdisc, hVlim⟩ := h_int_zero_soft_samples_converge
      F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim γ hγ hsupport
      M ξ hM hξ hξ' hnpos hcutoff I I Y hI hI hY hneI hneI hneY
    have hh := int_zero_opt_negative_limsup P L I Y hneI hneY γ M hm₀ hsupport
      (fun j ω => (S true j ω, S false j ω)) hU V Vdisc hV hVdisc hVlim positive δ hδ
    cases positive <;> exact hh
  obtain ⟨a, A, b, θ, ha, hA, hb, hθ, n₀, hn₀, hcell⟩ :=
    h_int_cell_deficit F hexp hatom P hP μ hμ K 1 hK one_pos
  let η := ENNReal.ofReal ε
  have hη : 0 < η := ENNReal.ofReal_pos.mpr hε
  obtain ⟨B, hB, htail⟩ := int_zero_soft_height_tail P μ n t hq a A b θ ha hA hb hθ
    (by
      filter_upwards [hn.eventually_ge_atTop n₀, hcmp] with j hj hcomp i v hv
      have hn₁ : (1 : ℝ) ≤ n j := by exact_mod_cast hn₀.trans hj
      have hqn : q j ≤ envelopeB μ (1 / 10) 1 (n j) (t j) := by
        simpa only [q, scaleRA_one] using
          scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) one_pos hn₁ (t j)
      have hqK := hqn.trans (le_mul_of_one_le_left ((hq j).le.trans hqn) hK)
      have hroot := (scaleR_spec μ (zero_lt_one.trans_le hn₁) (t j)).2
      refine (measure_mono ?_).trans (hcell (t j) (ht j) (n j) hj (q j) (q j ^ 2) (hq j)
        (sq_pos_of_pos (hq j)) le_rfl hqK hcomp hroot 0 i v hv)
      rintro ω ⟨u, k, hu, hcost⟩
      exact ⟨vtx 0 u, vtx (n j) k, rfl, by simp only [vtx, sub_zero, Int.natCast_nonneg],
        by simp only [vtx, Int.cast_zero, sub_zero, one_mul, Int.cast_natCast, le_refl], hu, hcost⟩)
    η hη
  obtain ⟨i₀, hi₀⟩ := hneI
  obtain ⟨y₀, hy₀⟩ := hneY
  have hneI : I.Nonempty := ⟨i₀, hi₀⟩
  have hneY : Y.Nonempty := ⟨y₀, hy₀⟩
  let D := 2 * (B + 1) + M * (Metric.diam I + |i₀| + (Metric.diam Y + |y₀|))
  -- Allow one δ₀ for the test and one for the perturbation, with slack below M * g / 8.
  let δ₀ := M * g / 32
  have hδ₀ : 0 < δ₀ := div_pos (mul_pos (by linarith only [hM]) hg) (by norm_num)
  let d := 2 * δ₀ + D
  let box := Icc (-d) d ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)
  let W := {p : ℝ × ℝ × ℝ | (g / 8 ≤ Metric.infDist p.1 I) ∧ c p ≤ 2 * δ₀}
  have hW : IsClosed W :=
    (isClosed_le continuous_const ((Metric.continuous_infDist_pt I).comp continuous_fst)).inter
      (isClosed_le hc continuous_const)
  let C := {F : intEpiSpace | ∃ p ∈ box ∩ W, intEpiReach F p.1 p.2.1 p.2.2}
  have hC : IsClosed C :=
    int_zero_opt_window_closed _ ((isCompact_Icc.prod (isCompact_Icc.prod
      isCompact_Icc)).inter_right hW)
  have hnull : (L : Measure intEpiSpace) C = 0 := by
    have hae : ∀ᵐ F ∂(L : Measure intEpiSpace), ¬ F ∈ C := by
      filter_upwards [hsupport] with F hF
      rintro ⟨p, hp, hr⟩
      have hpen := mul_le_mul_of_nonneg_left
        (add_le_add hp.2.1 (Metric.infDist_nonneg (x := p.2.1) (s := Y))) hm₀
      have ht' := hF p.1 p.2.1 p.2.2 hr
      have hs : c p ≤ 2 * δ₀ := hp.2.2
      dsimp only [c, intZeroSoftCost, δ₀] at hs
      linarith only [hpen, ht', hs, mul_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) hM) hg]
    exact measure_eq_zero_iff_ae_notMem.mpr hae
  have hCprob : Filter.limsup (fun j => (Ldisc j : Measure intEpiSpace) C) atTop ≤ 0 :=
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hC).trans_eq hnull
  have hgeodesic := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F
    ((h_assumptionW F hexp hatom).2) P hP
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hδle
  let T (j : ℕ) := {ω | ∃ p : ℝ × ℝ × ℝ, intEpiReach (E j ω) p.1 p.2.1 p.2.2 ∧
    p.2.2 < -B - 1 - |p.1|}
  let Neg (j : ℕ) := {ω | S positive j ω < ((-δ : ℝ) : EReal)}
  calc
    _ ≤ Filter.limsup (fun j => (P (Neg j) + (Ldisc j : Measure intEpiSpace) C) + η) atTop := by
      refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [htail, hn.eventually_ge_atTop 2,
        int_zero_soft_perturb_small μ n t hn ht hnpos hq K hK hcmp ξ hξ positive δ₀ hδ₀]
        with j hj hjn hpert
      have hsub :
          P {ω |
            S positive j ω < (δ : EReal) ∧ (ω ∈ Neg j ∨
              ¬ ∃ (i y : ℤ)
                (p : (latticeGraph 1).Walk (vtx 0 i) (vtx (intNomeetLength (m j) 1) y)),
                |i| ≤ (intNomeetCutoff (m j) ξ : ℤ) ∧
                Metric.infDist (intSpace (t j) (q j ^ 2) (sq_pos_of_pos (hq j)) 0 i) I < g / 8 ∧
                p.IsPath ∧ IsStripWalk 0 (intNomeetLength (m j) 1) p ∧
                (intSoftPathCost μ (t j) (intNomeetTilt μ (m j) (t j) γ) (q j) (q j ^ 2) M
                  (if positive then intNomeetPerturbation (m j) else -intNomeetPerturbation (m j))
                  (hq j) (sq_pos_of_pos (hq j)) (intNomeetLength (m j) 1) I Y hneI hneY ω p :
                  EReal) = S positive j ω)} ≤ P ((Neg j ∪ E j ⁻¹' C) ∪ T j) := by
        apply measure_mono_ae
        filter_upwards [hgeodesic] with ω hω
        rintro ⟨hf, hneg' | hbad⟩
        · exact Or.inl (Or.inl hneg')
        by_cases ht' : ω ∈ T j
        · exact Or.inr ht'
        apply Or.inl ∘ Or.inr
        have hlow (p : ℝ × ℝ × ℝ)
            (hr : intEpiReach (E j ω) p.1 p.2.1 p.2.2) : -B - 1 - |p.1| ≤ p.2.2 :=
          le_of_not_gt fun hlt => ht' ⟨p, hr, hlt⟩
        have hco : intZeroSoftCoercive (E j ω) c D :=
          int_zero_soft_coercive_of_lower (E j ω) I Y hI hY hi₀ hy₀ γ M B hγ hM hB hlow
        have heq : S positive j ω = intZeroSoftRestricted (E j ω) c (R j) (e j) :=
          int_zero_softSample_eq_restricted μ (m j) (t j) γ ξ M positive I Y hneI hneY
            (hq j) hjn ω
        obtain ⟨p, hp, hpR, hscore⟩ := int_zero_opt_attain_restricted (E j ω) c hc D (R j)
          hco (e j) (continuous_const.mul continuous_id) δ₀ hpert δ (heq ▸ hf)
        rw [← heq] at hscore
        have hn₂ : (0 : ℤ) + 2 ≤ (n j : ℤ) := by exact_mod_cast hjn
        have hgeo (i y : ℤ) := hω 0 (n j) hn₂ (vtx 0 i) (vtx (n j) y)
          ⟨le_rfl, Int.natCast_nonneg _⟩ ⟨Int.natCast_nonneg _, le_rfl⟩
        obtain ⟨i, y, path, hi, hx, hpath, hstrip, hval⟩ :=
          int_zero_opt_same_pair μ (m j) (t j) γ ξ M positive I Y hneI hneY
            (hq j) ω hgeo p hp hpR hscore
        have hfar : g / 8 ≤ Metric.infDist p.1 I := by
          apply le_of_not_gt
          intro hnear
          exact hbad ⟨i, y, path, hi, hx ▸ hnear, hpath, hstrip, hval⟩
        have hcost : c p ≤ 2 * δ₀ := by
          have hreal : c p + e j p.1 < δ := EReal.coe_lt_coe_iff.mp (hscore.trans_lt hf)
          have hsmall := (abs_le.mp (hpert p.1 hpR)).1
          linarith only [hreal, hsmall, hδle]
        exact ⟨p, ⟨int_zero_opt_mem_box (by linarith only [hco p hp, hcost]), hfar, hcost⟩, hp⟩
      apply hsub.trans
      have hpush : (Ldisc j : Measure intEpiSpace) C = P (E j ⁻¹' C) := by
        have hmap' : (Ldisc j : Measure intEpiSpace) = P.map (E j) := hmap j
        rw [hmap', Measure.map_apply (hE j) hC.measurableSet]
      rw [hpush]
      exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) hj)
    _ = Filter.limsup (fun j => P (Neg j) + (Ldisc j : Measure intEpiSpace) C) atTop + η :=
      limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ ENNReal.ofReal ε := by
      have hconv : Tendsto (fun j => (Ldisc j : Measure intEpiSpace) C) atTop (𝓝 0) :=
        tendsto_of_le_liminf_of_limsup_le bot_le hCprob
      have hsum : Filter.limsup (fun j => P (Neg j) + (Ldisc j : Measure intEpiSpace) C)
          atTop ≤ 0 :=
        (ENNReal.limsup_add_of_right_tendsto_zero hconv (fun j => P (Neg j))).le.trans (hneg δ hδ)
      exact (add_le_add hsum (le_refl η)).trans_eq (zero_add η)

/-- Near zero, a discrete soft minimum has a simple strip optimizer starting near its entrance set.
-/
theorem int_zero_soft_optimizer_error_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_int_cell_deficit : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
        ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
        ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
        scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
          let p := symmSecant μ t (w / n)
          P {ω | ∃ x y : Vertex 1,
            x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
            intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
            intFreeCost μ t p q hq ω x y <
              c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
            ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
    (h_int_zero_soft_samples_converge : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (hq : ∀ j, 0 < scaleR μ (n j) (t j))
      (K : ℝ) (_hK : 1 ≤ K)
      (_hcmp : ∀ᶠ j in atTop,
        envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
      (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
      (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
        P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
      (_hlim : Tendsto Ldisc atTop (𝓝 L))
      (γ : ℝ) (_hγ : |γ| ≤ 1)
      (_hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
        ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
      (M ξ : ℝ) (_hM : 10 ≤ M) (_hξ : 0 < ξ) (_hξ' : ξ ≤ 1 / 6)
      (hnpos : ∀ j, 0 < n j)
      (_hcutoff : Tendsto (fun j =>
        (intNomeetCutoff (⟨n j, hnpos j⟩ : ℕ+) ξ : ℝ) / scaleR μ (n j) (t j) ^ 2)
        atTop atTop)
      (I J Y : Set ℝ) (_hI : IsCompact I) (_hJ : IsCompact J) (_hY : IsCompact Y)
      (hneI : I.Nonempty) (hneJ : J.Nonempty) (hneY : Y.Nonempty),
      ∃ (V : ProbabilityMeasure (EReal × EReal)) (Vdisc : ℕ → ProbabilityMeasure (EReal × EReal)),
        (V : Measure (EReal × EReal)) = (L : Measure intEpiSpace).map
          (fun E => (intZeroSoftValue E I Y hneI hneY γ M, intZeroSoftValue E J Y hneJ hneY γ M)) ∧
        (∀ j, (Vdisc j : Measure (EReal × EReal)) = P.map (fun ω =>
          (intZeroSoftSample μ ⟨n j, hnpos j⟩ (t j) γ ξ M true I Y hneI hneY (hq j) ω,
           intZeroSoftSample μ ⟨n j, hnpos j⟩ (t j) γ ξ M false J Y hneJ hneY (hq j) ω))) ∧
        Tendsto Vdisc atTop (𝓝 V))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L))
    (γ : ℝ) (hγ : |γ| ≤ 1)
    (hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (M ξ : ℝ) (hM : 10 ≤ M) (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 6)
    (hnpos : ∀ j, 0 < n j)
    (hcutoff : Tendsto (fun j =>
      (intNomeetCutoff (⟨n j, hnpos j⟩ : ℕ+) ξ : ℝ) / scaleR μ (n j) (t j) ^ 2)
      atTop atTop)
    (I Y : Set ℝ) (hI : IsCompact I) (hY : IsCompact Y)
    (hneI : I.Nonempty) (hneY : Y.Nonempty) (positive : Bool)
    (g : ℝ) (hg : 0 < g) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      Filter.limsup (fun j =>
        let m : ℕ+ := ⟨n j, hnpos j⟩
        let q := scaleR μ (n j) (t j)
        let w := q ^ 2
        let hw := sq_pos_of_pos (hq j)
        let b := intNomeetTilt μ m (t j) γ
        let N := intNomeetLength m 1
        let e := if positive then intNomeetPerturbation m else -intNomeetPerturbation m
        P {ω |
          let f := intZeroSoftSample μ m (t j) γ ξ M positive I Y hneI hneY (hq j) ω
          f < (δ : EReal) ∧ (f < ((-δ : ℝ) : EReal) ∨
            ¬ ∃ (i y : ℤ) (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N y)),
              |i| ≤ (intNomeetCutoff m ξ : ℤ) ∧
              Metric.infDist (intSpace (t j) w hw 0 i) I < g / 8 ∧
              p.IsPath ∧ IsStripWalk 0 N p ∧
              (intSoftPathCost μ (t j) b q w M e (hq j) hw N I Y hneI hneY ω p : EReal) = f)})
        atTop ≤ ENNReal.ofReal ε :=
  int_zero_soft_optimizer_error_of_inputs_core h_assumptionW h_int_cell_deficit
    h_int_zero_soft_samples_converge F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap
    hlim γ hγ hsupport M ξ hM hξ hξ' hnpos hcutoff I Y hI hY hneI hneY positive g hg ε hε

end FPPLattice
