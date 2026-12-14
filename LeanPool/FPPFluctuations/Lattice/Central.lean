/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Central.Value
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import LeanPool.FPPFluctuations.Lattice.Central.Contradiction
import LeanPool.FPPFluctuations.Lattice.ApCells.Connect
import LeanPool.FPPFluctuations.Lattice.ApCells.Pair
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.ApLarge
import LeanPool.FPPFluctuations.Lattice.ApRecord.Witnesses
import LeanPool.FPPFluctuations.Lattice.ApTight
import LeanPool.FPPFluctuations.Lattice.Balance
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Sequences
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-!
# Central aperture cost

Tightness and deterministic convex limits bound the penalized value on the middle
strip. The two short connectors join its optimizing endpoints to the original chord.
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)

private def apertureCentral_subseq {P : Measure (Config 1)} {μ : PtNorm 1} {t₀ : ℝ}
    (S : ApertureRecordSeq P μ t₀) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ApertureRecordSeq P μ t₀ where
  n := S.n ∘ φ
  strictMono := S.strictMono.comp hφ
  one_le j := S.one_le (φ j)
  tendsto := S.tendsto.comp hφ.tendsto_atTop
  reg j := S.reg (φ j)
  y := S.y ∘ φ
  abs_y_le j := S.abs_y_le (φ j)
  x := S.x ∘ φ
  one_le_x j := S.one_le_x (φ j)
  fail j := S.fail (φ j)

private theorem apertureCentral_tendsto_locallyUniformly_in_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → Field) (hU : ∀ j, Measurable (U j))
    (Λ : ProbabilityMeasure Field) (hΛ : Tendsto (fun j =>
      ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (U j)) atTop (𝓝 Λ))
    (H : ℝ → ℝ) (hdet : ∀ᵐ f ∂(Λ : Measure Field), ∀ z, f z = H (z 1 - z 0))
    (R ε : ℝ) (_hR : 0 < R) (hε : 0 < ε) :
    Tendsto (fun j => P {ω | ∃ z : Plane, ‖z‖ ≤ R ∧ ε < |U j ω z - H (z 1 - z 0)|})
      atTop (𝓝 0) := by
  obtain ⟨f₀, hf₀⟩ := hdet.exists
  let K := Metric.closedBall (0 : Plane) R
  let E := {f : Field | ∀ z ∈ K, dist (f z) (f₀ z) < ε}
  have hE : E ∈ 𝓝 f₀ := by
    have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      (tendsto_id : Tendsto (id : Field → Field) (𝓝 f₀) (𝓝 f₀))) K (isCompact_closedBall _ _)
    exact (Metric.tendstoUniformlyOn_iff.mp hu ε hε).mono fun _ hf z hz =>
      (dist_comm _ _).trans_lt (hf z hz)
  obtain ⟨O, hOE, hO, hfO⟩ := mem_nhds_iff.mp hE
  have hzero : (Λ : Measure Field) Oᶜ = 0 := by
    apply ae_iff.mp
    filter_upwards [hdet] with f hf
    have he : f = f₀ := ContinuousMap.ext fun z => (hf z).trans (hf₀ z).symm
    simpa only [he, mem_compl_iff, not_not] using hfO
  let ν (j : ℕ) := ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (U j)
  have hν : Tendsto (fun j => (ν j : Measure Field) Oᶜ) atTop (𝓝 0) := by
    refine tendsto_of_le_liminf_of_limsup_le zero_le ?_
    exact (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hΛ hO.isClosed_compl).trans
      hzero.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hν (fun _ => zero_le) ?_
  intro j
  change _ ≤ (P.map (U j)) Oᶜ
  rw [Measure.map_apply (hU j) hO.measurableSet.compl]
  apply measure_mono
  rintro ω ⟨z, hz, hw⟩ hmem
  have hnear := hOE hmem z (by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hz)
  rw [Real.dist_eq, hf₀ z] at hnear
  exact (not_lt_of_ge hnear.le) hw

private theorem apertureCentral_penalty_upper (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h) (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h))
    (M lam : ℝ) (hM : 1 ≤ M) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (U : ℕ → Config 1 → Field) (hU : ∀ j, Measurable (U j))
    (hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : Plane,
      (S.chart hQ j).penalized μ (N j) M lam ω z = (U j ω z : EReal))
    (htight : IsTightMeasureSet (range fun j => P.map (U j)))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => P {ω | 2 * M * lam + ε < U j ω 0}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro q hq
  by_contra! hbad
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  let law (j : ℕ) := ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1)) (U
    j)
  have hT : IsTightMeasureSet {((ν : ProbabilityMeasure Field) : Measure Field) | ν ∈ range law} :=
    by
    apply htight.subset
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  obtain ⟨Λ, _, ψ, hψ, hΛ⟩ := (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
    (x := law ∘ φ) (fun j => subset_closure (mem_range_self (φ j)))
  let ρ := φ ∘ ψ
  have hρ := (hφ.comp hψ).tendsto_atTop
  let S' := apertureCentral_subseq S ρ (hφ.comp hψ)
  have hQ' : ∀ j, 0 < S'.Q j := fun j => hQ (ρ j)
  have hN' : Tendsto (fun j => ((N ∘ ρ) j : ℝ) / S'.n j) atTop (𝓝 h) := hN.comp hρ
  have hrepr' : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : Plane,
      (S'.chart hQ' j).penalized μ ((N ∘ ρ) j) M lam ω z = ((U ∘ ρ) j ω z : EReal) :=
    hρ.eventually hrepr
  obtain ⟨H, hH, hc, hdet⟩ := exists_aperturePenalty_limit_convex F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S' hQ' (N ∘ ρ) h hh hN' M lam hM hlam hlam₁
    (U ∘ ρ) (fun j => hU (ρ j)) hrepr' Λ hΛ
  have hup := apertureCentral_tendsto_locallyUniformly_in_probability P (U ∘ ρ)
    (fun j => hU (ρ j)) Λ hΛ H hdet
  have hH₀ := aperturePenalty_H_zero_le F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S' hQ' (N ∘ ρ) h hh hN' M lam hM hlam hlam₁
    (U ∘ ρ) (fun j => hU (ρ j)) hrepr' H hH hc hup
  obtain ⟨j, hj⟩ := ((hup 1 ε one_pos hε).eventually (gt_mem_nhds hq)).exists
  have hsub : {ω | 2 * M * lam + ε < U (ρ j) ω 0} ⊆
      {ω | ∃ z : Plane, ‖z‖ ≤ 1 ∧ ε < |(U ∘ ρ) j ω z - H (z 1 - z 0)|} := by
    intro ω hω
    refine ⟨0, by simp, ?_⟩
    have hw : 2 * M * lam + ε < U (ρ j) ω 0 := hω
    rw [show (0 : Plane) 1 - (0 : Plane) 0 = 0 by simp]
    exact (show ε < U (ρ j) ω 0 - H 0 by linarith only [hw, hH₀]).trans_le (le_abs_self _)
  have hb : q < P {ω | 2 * M * lam + ε < U (ρ j) ω 0} := not_not.mp (hbad (ψ j))
  exact (not_lt_of_ge (hb.le.trans (measure_mono hsub))) hj

private theorem apertureCentral_tendsto_round_ratio (n : ℕ → ℕ)
    (hn₀ : ∀ j, 0 < n j) (hn : Tendsto (fun j => (n j : ℝ)) atTop atTop) (a : ℝ) :
    Tendsto (fun j => ((round ((n j : ℝ) * a) : ℤ) : ℝ) / n j) atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun j => (1 / 2 : ℝ) / n j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
      hn.inv_tendsto_atTop.const_mul (1 / 2 : ℝ)
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) ht
  have hj : 0 < (n j : ℝ) := Nat.cast_pos.mpr (hn₀ j)
  rw [Real.dist_eq, show ((round ((n j : ℝ) * a) : ℤ) : ℝ) / n j - a =
      (((round ((n j : ℝ) * a) : ℤ) : ℝ) - (n j : ℝ) * a) / n j by field_simp,
    abs_div, abs_of_pos hj, abs_sub_comm]
  exact div_le_div_of_nonneg_right (abs_sub_round _) hj.le

private theorem apertureCentral_longitudinal_cell (c : ApertureChart) (μ : PtNorm 1)
    (a : ℝ) (i : ℤ) :
    |(c.coords μ (vtx (round (c.length * a)) i)).1 - a| ≤ 1 / (2 * c.length) := by
  change |((round (c.length * a) : ℤ) : ℝ) / c.length - a| ≤ _
  rw [show ((round (c.length * a) : ℤ) : ℝ) / c.length - a =
    (((round (c.length * a) : ℤ) : ℝ) - c.length * a) / c.length by field_simp [c.length_pos.ne'],
    abs_div, abs_of_pos c.length_pos, abs_sub_comm, ← div_div]
  exact div_le_div_of_nonneg_right (abs_sub_round _) c.length_pos.le

private theorem apertureCentral_anchor_zero (c : ApertureChart) (μ : PtNorm 1) :
    c.anchor μ (0, 0) = 0 := by
  simp only [ApertureChart.anchor, mul_zero, add_zero, round_zero]
  rfl

private theorem apertureCentral_anchor_one {P : Measure (Config 1)} {μ : PtNorm 1} {t₀ : ℝ}
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j) (j : ℕ) :
    (S.chart hQ j).anchor μ (1, 0) = vtx (S.n j) (S.y j) := by
  have hn : (S.n j : ℝ) ≠ 0 := (S.chart hQ j).length_pos.ne'
  simp only [ApertureChart.anchor, ApertureRecordSeq.chart, mul_one, mul_zero, add_zero,
    div_mul_cancel₀ _ hn, round_natCast, round_intCast]

private theorem apertureCentral_strip_to_free (c : ApertureChart) (μ : PtNorm 1)
    (a m : ℤ) {N : ℤ} (hN : 2 ≤ N) (i k : ℤ) (ω : Config 1)
    (M lam U : ℝ) (hM : 0 ≤ M)
    (hp : c.penaltyPair μ N M lam (translate (vtx a m) ω) 0 i k = (U : EReal)) :
    c.reduced μ (c.secant μ) (vtx a (i + m)) (vtx (a + N) (k + m))
      (passageTime ω (vtx a (i + m)) (vtx (a + N) (k + m)) : ℝ) ≤ U := by
  let x := vtx a (i + m)
  let y := vtx (a + N) (k + m)
  have hfin : stripTime a (a + N) ω x y ≠ ∞ :=
    (stripTime_lt_top (show a + 2 ≤ a + N by omega) ω
      (show InStrip a (a + N) x from ⟨le_rfl, show a ≤ a + N by omega⟩)
      (show InStrip a (a + N) y from ⟨show a ≤ a + N by omega, le_rfl⟩)).ne
  have htime := ENNReal.toReal_mono hfin (passageTime_le_stripTime a (a + N) ω x y)
  have hpen := congrArg EReal.toReal hp
  rw [c.penaltyPair_eq_coe μ hN, EReal.toReal_coe, EReal.toReal_coe,
    apertureCentral_stripKernel_translate c μ a m hN, EReal.toReal_coe] at hpen
  have hfree : c.reduced μ (c.secant μ) x y (passageTime ω x y : ℝ) ≤
      c.reduced μ (c.secant μ) x y (stripTime a (a + N) ω x y).toReal :=
    div_le_div_of_nonneg_right (sub_le_sub_right htime _) c.Q_pos.le
  refine hfree.trans ?_
  linarith only [hpen, aperturePenalty_nonneg hM lam ((c.coords μ (vtx 0 i)).2 - (0 : Plane) 0),
    aperturePenalty_nonneg hM lam ((c.coords μ (vtx N k)).2 - (0 : Plane) 1)]

private theorem apertureCentral_tail_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    apertureCellTail a ≤ apertureCellTail b :=
  max_le_max (Real.rpow_le_rpow ha hab (by norm_num)) hab

private theorem apertureCentral_choose_connector
    (C θ ε : ℝ) (hε : 0 < ε) (v : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧
      C * (θ * a + a ^ ((1 : ℝ) / 3) * apertureCellTail v) < ε / 8 := by
  have hc : ContinuousAt (fun a : ℝ =>
      C * (θ * a + a ^ ((1 : ℝ) / 3) * apertureCellTail v)) 0 := by
    exact continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).add
      ((Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))).mul continuousAt_const))
  have hg : {a : ℝ | C * (θ * a + a ^ ((1 : ℝ) / 3) * apertureCellTail v) < ε / 8} ∈
      𝓝 (0 : ℝ) :=
    hc.tendsto (gt_mem_nhds (by simpa only [mul_zero, Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠
      0),
      zero_mul, add_zero] using (show 0 < ε / 8 by positivity)))
  have hb : ∀ᶠ a : ℝ in 𝓝[>] 0, C * (θ * a + a ^ ((1 : ℝ) / 3) * apertureCellTail v) < ε / 8 :=
    nhdsWithin_le_nhds hg
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨a, ha, hp⟩ := (ha.and hb).exists
  exact ⟨a, ha.1, ha.2, hp⟩

private theorem apertureCentral_choose_penalty (a θ Z ε : ℝ)
    (ha : 0 < a) (hθ : 0 < θ) (hZ : 0 < Z) (hε : 0 < ε) :
    ∃ M lam : ℝ, 1 ≤ M ∧ 0 < lam ∧ lam ≤ 1 ∧ 2 * M * lam ≤ min 1 (ε / 4) ∧
      Z + 2 ≤ (M - 1 / 4) * (θ * a / 4) := by
  let D := θ * a / 4
  have hD : 0 < D := by dsimp [D]; positivity
  let M := (Z + 2) / D + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (div_nonneg (by positivity) hD.le)
  have hM₀ := zero_lt_one.trans_le hM
  let lam := min 1 (min 1 (ε / 4) / (2 * M))
  have hlam : 0 < lam := lt_min one_pos (div_pos (lt_min one_pos (by positivity)) (by positivity))
  refine ⟨M, lam, hM, hlam, min_le_left _ _, ?_, ?_⟩
  · rw [mul_comm (2 * M)]
    exact (le_div_iff₀ (by positivity : 0 < 2 * M)).mp (min_le_right 1 _)
  · change Z + 2 ≤ (((Z + 2) / D + 1) - 1 / 4) * D
    rw [sub_mul, add_mul, div_mul_cancel₀ _ hD.ne', one_mul]
    linarith only [hD]

private theorem apertureCentral_inverse_bound {w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    (h : 1 / (2 * b) ≤ w) :
    1 / (2 * w) ≤ b := by
  apply (div_le_iff₀ (by positivity)).mpr
  have hh := (div_le_iff₀ (show 0 < 2 * b by positivity)).mp h
  linarith only [hh, show w * (2 * b) = b * (2 * w) by ring]

private theorem apertureCentral_record_reduced_eq
    {P : Measure (Config 1)} {μ : PtNorm 1} {t₀ : ℝ}
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j) (j : ℕ) (ω : Config 1) :
    let c := S.chart hQ j
    c.reduced μ (c.secant μ) 0 (vtx (S.n j) (S.y j))
        (passageTime ω 0 (vtx (S.n j) (S.y j)) : ℝ) =
      ((passageTime ω 0 (vtx (S.n j) (S.y j)) : ℝ) -
        (S.n j : ℝ) * slopeCost μ ((S.y j : ℝ) / S.n j)) / c.Q := by
  have hn := (S.chart hQ j).length_pos.ne'
  change (S.n j : ℝ) ≠ 0 at hn
  simp only [ApertureChart.reduced, ApertureChart.linear, ApertureRecordSeq.chart,
    vtx.eq_1, vtxY, show (0 : Vertex 1).1 = 0 from rfl, show (0 : Vertex 1).2 0 = 0 from rfl,
    Int.cast_zero, Int.cast_natCast, sub_zero, div_mul_cancel₀ _ hn, sub_self, mul_zero, add_zero]

private theorem apertureCentral_measure_le_of_good
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B C D E : Set Ω) (q : ℝ≥0∞)
    (hA : P A ≤ q) (hB : P B ≤ q) (hC : P C ≤ q) (hD : P D ≤ q)
    {g : Ω → Prop} (hg : ∀ᵐ ω ∂P, g ω)
    (h : ∀ ω, g ω → ω ∉ A → ω ∉ B → ω ∉ C → ω ∉ D → ω ∉ E) :
    P E ≤ q + q + (q + q) := by
  have hsub : E ⊆ (A ∪ B) ∪ ((C ∪ D) ∪ {ω | ¬g ω}) := by
    intro ω hw
    by_contra hb
    simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hb
    exact h ω hb.2.2 hb.1.1 hb.1.2 hb.2.1.1 hb.2.1.2 hw
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine add_le_add ((measure_union_le _ _).trans (add_le_add hA hB)) ?_
  exact (measure_union_le _ _).trans (by
    simpa only [ae_iff.mp hg, add_zero] using (measure_union_le C D).trans (add_le_add hC hD))

/-- The positive part of the central normalized excess converges in probability to zero. -/
theorem apertureRecord_posPart_tendstoInMeasure (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j) :
    TendstoInMeasure P (fun j ω => max 0
      (((passageTime ω 0 (vtx (S.n j) (S.y j)) : ℝ) -
        (S.n j : ℝ) * slopeCost μ ((S.y j : ℝ) / S.n j)) / (S.chart hQ j).Q))
      atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro q hq
  by_cases hqtop : q = ∞
  · exact Eventually.of_forall fun _ => hqtop ▸ le_top
  let η := q.toReal / 4
  have hη : 0 < η := by dsimp [η]; exact div_pos (ENNReal.toReal_pos hq.ne' hqtop) (by norm_num)
  let c := S.chart hQ
  obtain ⟨C, θ₀, hC, hθ₀, hconn⟩ := exists_measure_aperture_connect_le F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  let θ := min θ₀ 1
  have hθ : 0 < θ := lt_min hθ₀ one_pos
  have hvlim : Tendsto (fun v : ℝ => C * Real.exp (-v)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  obtain ⟨v, hv, hvη⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hvlim.eventually (gt_mem_nhds hη))).exists
  obtain ⟨a, ha, ha₁, hac⟩ := apertureCentral_choose_connector C θ ε hε v
  let n (j : ℕ) := (S.n j : ℝ)
  let l (j : ℕ) := round (n j * a)
  let u (j : ℕ) := round (n j * (1 - a))
  let N (j : ℕ) := u j - l j
  let h := 1 - 2 * a
  have hh : 0 < h := by dsimp [h]; linarith only [ha₁]
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp S.strictMono.tendsto_atTop
  have hl := apertureCentral_tendsto_round_ratio S.n (fun j => S.one_le j) hn a
  have hu := apertureCentral_tendsto_round_ratio S.n (fun j => S.one_le j) hn (1 - a)
  have hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h) := by
    simpa only [N, l, u, n, Int.cast_sub, sub_div, h, show 1 - a - a = 1 - 2 * a by ring] using
      hu.sub hl
  obtain ⟨Z, hZ, hcollapse⟩ := aperturePenalty_collapse F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN η hη
  obtain ⟨M, lam, hM, hlam, hlam₁, hMl, hMZ⟩ := apertureCentral_choose_penalty a θ Z ε ha hθ hZ hε
  obtain ⟨U, hU, hrep, _, hT⟩ := exists_aperturePenalty_tight F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN M lam hM hlam hlam₁
  have hup := apertureCentral_penalty_upper F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN M lam hM hlam hlam₁
    U hU (hrep.mono fun _ hj => hj.1.mono fun _ hw z => (hw z).1) hT (ε / 4) (by positivity)
  have hup' := hup.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  have hconn' := hconn S hQ a θ ha (by linarith only [ha₁]) hθ (min_le_left _ _)
  obtain ⟨_, _, hsize⟩ := apertureRecord_sizes_of_bounds F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, _, _, hw, _, _, _, _⟩ := hsize S hQ
  filter_upwards [hcollapse, hrep, hup', hconn', apertureCentral_eventually_length_ge_two S N hh hN,
    hw.eventually_ge_atTop (max M (1 / (2 * (θ * a / 4)))),
    hn.eventually_ge_atTop (1 / (2 * (θ * a / 2)))] with j hcoll hjrep hju hjconn hjN hjw hjn
  let s := (c j).secant μ
  let d := C * (θ * a + a ^ ((1 : ℝ) / 3) * apertureCellTail (v / S.x j))
  let e := vtx (S.n j) (S.y j)
  let m := round ((c j).slope * l j)
  let w := vtx (l j) m
  let A := {ω | ∃ x ∈ (c j).cell μ (a, 0) (θ * a),
    d < max ((c j).reduced μ s 0 x (passageTime ω 0 x : ℝ))
      ((c j).reduced μ s x ((c j).anchor μ (a + a, 0)) (passageTime ω x ((c j).anchor μ (a + a,
        0)) : ℝ))}
  let B := {ω | ∃ y ∈ (c j).cell μ (1 - a, 0) (θ * a),
    d < max ((c j).reduced μ s ((c j).anchor μ (1 - a - a, 0)) y
        (passageTime ω ((c j).anchor μ (1 - a - a, 0)) y : ℝ))
      ((c j).reduced μ s y e (passageTime ω y e : ℝ))}
  let D := {ω | ∃ (M' lam' : ℝ), 1 ≤ M' ∧ 0 < lam' ∧ lam' ≤ 1 ∧ ∃ i k : ℤ,
      (c j).penaltyPair μ (N j) M' lam' ω 0 i k = (c j).penalized μ (N j) M' lam' ω 0 ∧
      2 * M' * lam' + M' / (c j).width μ + Z <
       (M' - 1 / 4) * (|((c j).coords μ (vtx 0 i)).2| + |((c j).coords μ (vtx (N j) k)).2|)}
  let J := {ω | 2 * M * lam + ε / 4 < U j ω 0}
  have hshift : MeasurePreserving (translate w) P P := IsIIDWeights.measurePreserving_translate hP w
  have hsz : |s - (c j).secant μ| * (c j).width μ ≤ (c j).Q := by simp [s, (c j).Q_pos.le]
  have hA : P A ≤ ENNReal.ofReal η := by
    have hbound := hjconn (a, 0) v s hv hsz
    dsimp only at hbound
    simp only [sub_self, apertureCentral_anchor_zero] at hbound
    exact hbound.trans (ENNReal.ofReal_le_ofReal hvη.le)
  have hB : P B ≤ ENNReal.ofReal η := by
    have hbound := hjconn (1 - a, 0) v s hv hsz
    dsimp only at hbound
    simp only [sub_add_cancel, apertureCentral_anchor_one] at hbound
    exact hbound.trans (ENNReal.ofReal_le_ofReal hvη.le)
  have hD : P (translate w ⁻¹' D) ≤ ENNReal.ofReal η := (hshift.measure_preimage_le D).trans hcoll
  have hJ : P (translate w ⁻¹' J) ≤ ENNReal.ofReal η := (hshift.measure_preimage_le J).trans hju.le
  have hgood := hshift.quasiMeasurePreserving.ae hjrep.1
  refine (apertureCentral_measure_le_of_good P A B (translate w ⁻¹' D) (translate w ⁻¹' J) _
    _ hA hB hD hJ hgood ?_).trans ?_
  · intro ω hω hωA hωB hωD hωJ
    obtain ⟨i, k, hik⟩ := (hω 0).2
    let x := vtx (l j) (i + m)
    let y := vtx (u j) (k + m)
    have hly : l j + N j = u j := by dsimp [N]; omega
    have hmid := apertureCentral_strip_to_free (c j) μ (l j) m hjN i k ω
      M lam (U j (translate w ω) 0) (zero_le_one.trans hM) hik
    rw [hly] at hmid
    have hJ' : U j (translate w ω) 0 ≤ 2 * M * lam + ε / 4 := le_of_not_gt hωJ
    have hmid' : (c j).reduced μ s x y (passageTime ω x y : ℝ) ≤ 2 * M * lam + ε / 4 :=
      hmid.trans hJ'
    have hsum : |((c j).coords μ (vtx 0 i)).2| + |((c j).coords μ (vtx (N j) k)).2| ≤
        θ * a / 4 := by
      have hh := le_of_not_gt fun hlt => hωD
        ⟨M, lam, hM, hlam, hlam₁, i, k, hik.trans (hω 0).1.symm, hlt⟩
      have hMw : M / (c j).width μ ≤ 1 := by
        apply (div_le_iff₀ ((c j).width_pos μ)).mpr
        simpa only [one_mul] using (le_max_left _ _).trans hjw
      have hM₀ : 0 < M - 1 / 4 := by linarith only [hM]
      refine le_of_mul_le_mul_left ?_ hM₀
      linarith only [hh, hMw, hMZ, hMl.trans (min_le_left 1 (ε / 4))]
    have hφ : |((c j).coords μ w).2| ≤ θ * a / 4 :=
      (apertureCentral_round_coord_bound _ _ _).trans
        (apertureCentral_inverse_bound ((c j).width_pos μ) (by positivity)
          ((le_max_right _ _).trans hjw))
    have hx : x ∈ (c j).cell μ (a, 0) (θ * a) := by
      constructor
      · exact (apertureCentral_longitudinal_cell (c j) μ a (i + m)).trans
          (apertureCentral_inverse_bound (c j).length_pos (by positivity) hjn)
      · rw [sub_zero, show x = vtx (0 + l j) (i + m) by rw [zero_add],
          apertureCentral_coords_snd_translate]
        exact (abs_add_le _ _).trans (by linarith only [hsum, hφ,
          (abs_nonneg ((c j).coords μ (vtx (N j) k)).2)])
    have hy : y ∈ (c j).cell μ (1 - a, 0) (θ * a) := by
      constructor
      · exact (apertureCentral_longitudinal_cell (c j) μ (1 - a) (k + m)).trans
          (apertureCentral_inverse_bound (c j).length_pos (by positivity) hjn)
      · rw [sub_zero, show y = vtx (N j + l j) (k + m) by rw [add_comm, hly],
          apertureCentral_coords_snd_translate]
        exact (abs_add_le _ _).trans (by linarith only [hsum, hφ,
          (abs_nonneg ((c j).coords μ (vtx 0 i)).2)])
    have hleft := (le_max_left _ _).trans (le_of_not_gt (fun hlt => hωA ⟨x, hx, hlt⟩))
    have hright := (le_max_right _ _).trans (le_of_not_gt (fun hlt => hωB ⟨y, hy, hlt⟩))
    have hd : d < ε / 8 := by
      have hv₀ := zero_le_one.trans hv
      have hvx : v / S.x j ≤ v := (div_le_iff₀ (zero_lt_one.trans_le (S.one_le_x j))).mpr
        (le_mul_of_one_le_right hv₀ (S.one_le_x j))
      exact (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left
          (apertureCentral_tail_mono (div_nonneg hv₀ (zero_le_one.trans (S.one_le_x j))) hvx)
          (Real.rpow_nonneg ha.le _)) _)
        hC.le).trans_lt hac
    have hr₁ := aperture_reduced_triangle (c j) μ s ω 0 x e
    have hr₂ := aperture_reduced_triangle (c j) μ s ω x y e
    have hcentral : (c j).reduced μ s 0 e (passageTime ω 0 e : ℝ) < ε := by
      refine (hr₁.trans (add_le_add le_rfl hr₂)).trans_lt ?_
      refine (add_le_add hleft (add_le_add hmid' hright)).trans_lt ?_
      have hmε : 2 * M * lam ≤ ε / 4 := hMl.trans (min_le_right _ _)
      linarith only [hd, hmε, hε]
    rw [apertureCentral_record_reduced_eq S hQ j ω] at hcentral
    intro hmem
    apply not_lt_of_ge (show ε ≤ _ from hmem)
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_lt hε hcentral
  · simp only [← ENNReal.ofReal_add hη.le hη.le]
    rw [← ENNReal.ofReal_add (add_nonneg hη.le hη.le) (add_nonneg hη.le hη.le),
      show η + η + (η + η) = q.toReal by dsimp [η]; ring, ENNReal.ofReal_toReal hqtop]

/-- The record argument gives a uniform bound on the aperture trial parameters. -/
theorem bddAbove_apertureA_of_bounds (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    BddAbove (apertureA P μ t₀ '' {s | 1 ≤ s}) := by
  by_contra hunb
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  obtain ⟨S⟩ := nonempty_apertureRecordSeq F hW P hP μ hμ t₀ hunb
  have hQ := apertureRecordQ_pos F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ
    hμ t₀ S
  have hx := bddAbove_apertureRecord_x F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P
    hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S
  exact apertureRecord_not_posPart_tendstoInMeasure F hW P hP μ hμ t₀ S hQ hx
    (apertureRecord_posPart_tendstoInMeasure F hexp hatom P hP μ hμ t₀ ht₀
      d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ)

end FPPLattice
