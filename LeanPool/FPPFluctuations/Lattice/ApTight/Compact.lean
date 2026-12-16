/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApTight.Penalty
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Tight
import LeanPool.FPPFluctuations.Lattice.ApTight.Global
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic.Linarith

/-! Continuous representatives of the attained infima and compactness of their laws. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem apTight_penaltyPair_sub_le (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) {M : ℝ} (hM : 0 ≤ M) (lam : ℝ) (ω : Config 1)
    (z w : EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    (c.penaltyPair μ N M lam ω z i j).toReal - (c.penaltyPair μ N M lam ω w i j).toReal ≤
      2 * M * dist z w := by
  let X := (c.coords μ (vtx 0 i)).2
  let Y := (c.coords μ (vtx N j)).2
  have hb (x : ℝ) (k : Fin 2) :
      aperturePenalty M lam (x - z k) - aperturePenalty M lam (x - w k) ≤ M * dist z w := by
    refine (le_abs_self _).trans ((aperturePenalty_abs_sub_le hM _ _ _).trans ?_)
    rw [show x - z k - (x - w k) = -(z k - w k) by ring, abs_neg, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (aperture_center_apply_abs_le_norm (z - w) k) hM
  simp only [c.penaltyPair_eq_coe μ hN, EReal.toReal_coe]
  change _ + (aperturePenalty M lam (X - z 0) + aperturePenalty M lam (Y - z 1)) -
    (_ + (aperturePenalty M lam (X - w 0) + aperturePenalty M lam (Y - w 1))) ≤ _
  linarith only [hb X 0, hb Y 1]

private theorem apTight_penalized_lipschitz (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) {g D M : ℝ} (hg : 0 ≤ g) (hD : 0 ≤ D) (hM : 1 ≤ M)
    (lam : ℝ) {ω : Config 1} (hω : c.kernelDeficit μ N g ω ≤ (D : EReal)) :
    LipschitzWith (Real.toNNReal (2 * M)) fun z => (c.penalized μ N M lam ω z).toReal := by
  have hM₀ := zero_le_one.trans hM
  have hreal (z : EuclideanSpace ℝ (Fin 2)) : c.penalized μ N M lam ω z =
      ((c.penalized μ N M lam ω z).toReal : EReal) := by
    obtain ⟨i, j, he, _⟩ := c.exists_penaltyPair_eq_penalized μ hN hg hD hM lam hω z
    rw [he, EReal.toReal_coe]
  have hsub (z w : EuclideanSpace ℝ (Fin 2)) :
      (c.penalized μ N M lam ω z).toReal - (c.penalized μ N M lam ω w).toReal ≤
        2 * M * dist z w := by
    obtain ⟨i, j, he, _⟩ := c.exists_penaltyPair_eq_penalized μ hN hg hD hM lam hω w
    have hle := c.penalized_le_penaltyPair μ N M lam ω z i j
    rw [hreal z, c.penaltyPair_eq_coe μ hN, EReal.coe_le_coe_iff] at hle
    rw [he, EReal.toReal_coe]
    refine (sub_le_sub_right hle _).trans ?_
    simpa only [c.penaltyPair_eq_coe μ hN, EReal.toReal_coe] using
      apTight_penaltyPair_sub_le c μ hN hM₀ lam ω z w i j
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg (by norm_num) hM₀), abs_sub_le_iff]
  exact ⟨hsub z w, dist_comm w z ▸ hsub w z⟩

theorem ApertureChart.kernelDeficit_eq_coe_toReal_of_lt_top (c : ApertureChart) (μ : PtNorm 1)
    (N : ℤ) (g : ℝ) {ω : Config 1} (hω : c.kernelDeficit μ N g ω < ⊤) :
    ((c.kernelDeficit μ N g ω).toReal : EReal) = c.kernelDeficit μ N g ω :=
  EReal.coe_toReal hω.ne
    (EReal.bot_lt_zero.trans_le (c.kernelDeficit_nonneg μ N g ω)).ne'

/-- The locally uniform representative on the finite-deficit event. -/
noncomputable def ApertureChart.penalizedMap (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) {g M : ℝ} (hg : 0 ≤ g) (hM : 1 ≤ M) (lam : ℝ) (ω : Config 1) :
    C(EuclideanSpace ℝ (Fin 2), ℝ) := by
  classical
  exact if hω : c.kernelDeficit μ N g ω < ⊤ then
    ⟨fun z => (c.penalized μ N M lam ω z).toReal,
      (apTight_penalized_lipschitz c μ hN hg
        (EReal.toReal_nonneg (c.kernelDeficit_nonneg μ N g ω)) hM lam
        (c.kernelDeficit_eq_coe_toReal_of_lt_top μ N g hω).ge).continuous⟩
    else 0

theorem ApertureChart.penalizedMap_apply_of_lt_top (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) {g M : ℝ} (hg : 0 ≤ g) (hM : 1 ≤ M)
    (lam : ℝ) {ω : Config 1} (hω : c.kernelDeficit μ N g ω < ⊤)
    (z : EuclideanSpace ℝ (Fin 2)) :
    c.penalizedMap μ hN hg hM lam ω z = (c.penalized μ N M lam ω z).toReal := by
  simp [ApertureChart.penalizedMap, hω]

theorem ApertureChart.measurable_penalizedMap (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) {g M : ℝ} (hg : 0 ≤ g) (hM : 1 ≤ M) (lam : ℝ) :
    Measurable (c.penalizedMap μ hN hg hM lam) := by
  classical
  rw [ContinuousMap.measurable_iff_eval]
  intro z
  have hf : MeasurableSet {ω | c.kernelDeficit μ N g ω < ⊤} :=
    measurableSet_lt (c.measurable_kernelDeficit μ hN g) measurable_const
  have hm : Measurable (fun ω => if c.kernelDeficit μ N g ω < ⊤ then
      (c.penalized μ N M lam ω z).toReal else 0) :=
    (c.measurable_penalized_toReal μ hN M lam z).ite hf measurable_const
  convert hm using 1
  funext ω
  by_cases hω : c.kernelDeficit μ N g ω < ⊤ <;> simp [ApertureChart.penalizedMap, hω]

theorem ApertureChart.lipschitz_penalizedMap (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) {g M : ℝ} (hg : 0 ≤ g) (hM : 1 ≤ M) (lam : ℝ) (ω : Config 1) :
    LipschitzWith (Real.toNNReal (2 * M))
      (c.penalizedMap μ hN hg hM lam ω : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  classical
  unfold ApertureChart.penalizedMap
  split_ifs with hω
  · exact apTight_penalized_lipschitz c μ hN hg
      (EReal.toReal_nonneg (c.kernelDeficit_nonneg μ N g ω)) hM lam
      (c.kernelDeficit_eq_coe_toReal_of_lt_top μ N g hω).ge
  · exact LipschitzWith.const' (α := EuclideanSpace ℝ (Fin 2)) 0

theorem ApertureChart.penalizedMap_eq_attained (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) {g M : ℝ} (hg : 0 ≤ g) (hM : 1 ≤ M)
    (lam : ℝ) {ω : Config 1} (hω : c.kernelDeficit μ N g ω < ⊤)
    (z : EuclideanSpace ℝ (Fin 2)) :
    c.penalized μ N M lam ω z = (c.penalizedMap μ hN hg hM lam ω z : EReal) ∧
    ∃ i j : ℤ, c.penaltyPair μ N M lam ω z i j = (c.penalizedMap μ hN hg hM lam ω z : EReal) := by
  obtain ⟨i, j, he, hij⟩ := c.exists_penaltyPair_eq_penalized μ hN hg
    (EReal.toReal_nonneg (c.kernelDeficit_nonneg μ N g ω)) hM lam
    (c.kernelDeficit_eq_coe_toReal_of_lt_top μ N g hω).ge z
  rw [c.penalizedMap_apply_of_lt_top μ hN hg hM lam hω]
  have hreal : c.penalized μ N M lam ω z = ((c.penalized μ N M lam ω z).toReal : EReal) := by
    rw [he, EReal.toReal_coe]
  exact ⟨hreal, i, j, hij.trans hreal⟩

private theorem apTight_integrable_test (F : Measure ℝ≥0)
    (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F)
    (P : Measure (Config 1)) [IsFiniteMeasure P] (hP : IsIIDWeights P F)
    (c : ApertureChart) (μ : PtNorm 1) {N : ℤ} (hN : 2 ≤ N) :
    Integrable (fun ω => (c.stripKernel μ N ω 0 0).toReal) P := by
  have hu : InStrip 0 N (vtx 0 0) := ⟨le_rfl, by change 0 ≤ N; omega⟩
  have hv : InStrip 0 N (vtx N 0) := ⟨by change 0 ≤ N; omega, le_rfl⟩
  obtain ⟨γ, hγ, _, _⟩ := exists_isStripWalk_isPath_length_le
    (show (0 : ℤ) + 2 ≤ N by omega) hu hv
  have hI : Integrable (fun ω => (stripTime 0 N ω (vtx 0 0) (vtx N 0)).toReal) P := by
    refine (IsIIDWeights.integrable_walkCost hP γ hF).mono'
      (measurable_stripTime 0 N _ _).ennreal_toReal.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa only [ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost 0 N ω γ hγ)
  simpa only [c.stripKernel_eq_coe_reduced μ hN, EReal.toReal_coe, ApertureChart.reduced,
    div_eq_mul_inv, Pi.sub_apply] using (hI.sub (integrable_const (c.linear μ (c.secant μ) (vtx 0
      0) (vtx N 0)))).mul_const c.Q⁻¹

theorem ApertureChart.integrable_penalizedMap (F : Measure ℝ≥0)
    (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F)
    (P : Measure (Config 1)) [IsFiniteMeasure P] (hP : IsIIDWeights P F)
    (c : ApertureChart) (μ : PtNorm 1) {N : ℤ} (hN : 2 ≤ N) {g M : ℝ}
    (hg : 0 ≤ g) (hM : 1 ≤ M) (lam : ℝ)
    (hfin : ∀ᵐ ω ∂P, c.kernelDeficit μ N g ω < ⊤)
    (hD : Integrable (fun ω => (c.kernelDeficit μ N g ω).toReal) P)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun ω => c.penalizedMap μ hN hg hM lam ω z) P := by
  let p := aperturePenalty M lam ((c.coords μ (vtx 0 0)).2 - z 0) +
    aperturePenalty M lam ((c.coords μ (vtx N 0)).2 - z 1)
  let A := M * (|z 0| + |z 1|)
  have hU := (apTight_integrable_test F hF P hP c μ hN).add (integrable_const p)
  refine ((hU.abs.add hD).add (integrable_const A)).mono'
    ((ContinuousMap.measurable_iff_eval.mp (c.measurable_penalizedMap μ hN hg hM lam)
      z).aestronglyMeasurable)
    ?_
  filter_upwards [hfin] with ω hω
  let D := (c.kernelDeficit μ N g ω).toReal
  have hD₀ : 0 ≤ D := EReal.toReal_nonneg (c.kernelDeficit_nonneg μ N g ω)
  obtain ⟨he, i, j, hij⟩ := c.penalizedMap_eq_attained μ hN hg hM lam hω z
  have hupper := c.penalized_le_penaltyPair μ N M lam ω z 0 0
  rw [he, c.penaltyPair_eq_coe μ hN, EReal.coe_le_coe_iff] at hupper
  have hlower := c.real_penaltyPair_lower μ hN hg hD₀ (zero_le_one.trans hM) lam
    (c.kernelDeficit_eq_coe_toReal_of_lt_top μ N g hω).ge z i j
  rw [hij, EReal.toReal_coe] at hlower
  have hpos : 0 ≤ (M - 1 / 4) * (|(c.coords μ (vtx 0 i)).2| + |(c.coords μ (vtx N j)).2|) :=
    mul_nonneg (by linarith only [hM]) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hA : 0 ≤ A := mul_nonneg (zero_le_one.trans hM) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [Real.norm_eq_abs, abs_le]
  change -(|(c.stripKernel μ N ω 0 0).toReal + p| + D + A) ≤ _ ∧
    _ ≤ |(c.stripKernel μ N ω 0 0).toReal + p| + D + A
  exact ⟨by linarith only [hlower, hpos, abs_nonneg ((c.stripKernel μ N ω 0 0).toReal + p)],
    by linarith only [hupper, hD₀, hA, le_abs_self ((c.stripKernel μ N ω 0 0).toReal + p)]⟩

private theorem apTight_isCompact_lipschitz {X : Type*} [PseudoMetricSpace X]
    (o : X) (K : ℝ≥0) (R : ℝ) :
    IsCompact {f : C(X, ℝ) | LipschitzWith K f ∧ |f o| ≤ R} := by
  let S : Set C(X, ℝ) := {f | LipschitzWith K f ∧ |f o| ≤ R}
  let T : Set (X → ℝ) := {f | LipschitzWith K f ∧ |f o| ≤ R}
  have himage : ContinuousMap.toFun '' S = T := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      exact ⟨⟨f, hf.1.continuous⟩, hf, rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous S
  · rw [himage]
    have hclosed : IsClosed T := by
      have hrepr : T = {f | |f o| ≤ R} ∩ ⋂ x : X, ⋂ y : X,
          {f | dist (f x) (f y) ≤ (K : ℝ) * dist x y} := by
        ext f
        simp only [T, mem_ofPred_eq, mem_inter_iff, mem_iInter, lipschitzWith_iff_dist_le_mul,
          and_comm]
      rw [hrepr]
      exact (isClosed_le (continuous_apply o).abs continuous_const).inter
        (isClosed_iInter fun x => isClosed_iInter fun y =>
          isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const)
    let B (x : X) := R + (K : ℝ) * dist x o
    refine (isCompact_univ_pi (s := fun x => Icc (-B x) (B x)) fun _ => isCompact_Icc)
      |>.of_isClosed_subset hclosed ?_
    intro f hf x _
    have hd := hf.1.dist_le_mul x o
    rw [Real.dist_eq] at hd
    apply abs_le.mp
    calc
      |f x| = |f x - f o + f o| := by rw [sub_add_cancel]
      _ ≤ |f x - f o| + |f o| := abs_add_le _ _
      _ ≤ B x := by dsimp [B]; linarith only [hd, hf.2]
  · apply UniformEquicontinuous.equicontinuous
    refine Metric.uniformEquicontinuous_of_continuity_modulus (fun d => (K : ℝ) * d) ?_
      _ (fun x y f => f.property.1.dist_le_mul x y)
    have hc : Continuous fun d : ℝ => (K : ℝ) * d := continuous_const.mul continuous_id
    have ht := hc.continuousAt (x := (0 : ℝ))
    change Tendsto _ (𝓝 0) (𝓝 ((K : ℝ) * 0)) at ht
    rwa [mul_zero] at ht

private theorem apTight_full_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (v : ℕ → Ω → ℝ) (hv : ∀ j, Measurable (v j))
    (ε : ℝ≥0∞) (hε : 0 < ε)
    (he : ∃ R : ℝ, ∀ᶠ j in atTop, P {ω | R < |v j ω|} ≤ ε) :
    ∃ R : ℝ, ∀ j, P {ω | R < |v j ω|} ≤ ε := by
  obtain ⟨R, hR⟩ := he
  obtain ⟨n, hn⟩ := eventually_atTop.mp hR
  have hsingle (j : ℕ) : ∃ r : ℝ, P {ω | r < |v j ω|} ≤ ε := by
    let : IsFiniteMeasure (P.map (v j)) := Measure.isFiniteMeasure_map P _
    obtain ⟨K, hK, htail⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := P.map (v j))) ε hε
    obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    refine ⟨r, (measure_mono (t := v j ⁻¹' Kᶜ) ?_).trans ?_⟩
    · exact fun ω (hω : r < |v j ω|) (hw : v j ω ∈ K) =>
        hω.not_ge (by simpa only [Real.norm_eq_abs] using hr _ hw)
    · rw [← Measure.map_apply (hv j) hK.isClosed.measurableSet.compl]
      exact htail _ (mem_singleton _)
  have hfinite (k : ℕ) : ∃ A : ℝ, ∀ j < k, P {ω | A < |v j ω|} ≤ ε := by
    induction k with
    | zero => exact ⟨0, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | succ k ih =>
      obtain ⟨A, hA⟩ := ih
      obtain ⟨r, hr⟩ := hsingle k
      refine ⟨max A r, fun j hj => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact (measure_mono fun _ hw => (le_max_left A r).trans_lt hw).trans (hA j hj')
      · exact (measure_mono fun _ hw => (le_max_right A r).trans_lt hw).trans hr
  obtain ⟨A, hA⟩ := hfinite n
  refine ⟨max R A, fun j => ?_⟩
  by_cases hj : n ≤ j
  · exact (measure_mono fun _ hw => (le_max_left R A).trans_lt hw).trans (hn j hj)
  · exact (measure_mono fun _ hw => (le_max_right R A).trans_lt hw).trans (hA j (lt_of_not_ge hj))

/-- The common Lipschitz bound lifts tight evaluation tails to compact-open tightness. -/
theorem aperture_tightMeasureSet_of_eval {Ω X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X]
    (P : Measure Ω) [IsFiniteMeasure P] (U : ℕ → Ω → C(X, ℝ))
    (hU : ∀ j, Measurable (U j)) (o : X) (K : ℝ≥0)
    (hLip : ∀ j ω, LipschitzWith K (U j ω : X → ℝ))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ j in atTop,
      P {ω | R < |U j ω o|} ≤ ENNReal.ofReal ε) :
    IsTightMeasureSet (Set.range fun j => P.map (U j)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨R, hR⟩ := apTight_full_tail P (fun j ω => U j ω o)
    (fun j => (ContinuousMap.measurable_eval o).comp (hU j)) ε hε (by
      obtain ⟨r, _, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
      obtain ⟨A, hA⟩ := htail r (ENNReal.ofReal_pos.mp hr)
      exact ⟨A, hA.mono fun _ hj => hj.trans hrε.le⟩)
  let S : Set C(X, ℝ) := {f | LipschitzWith K f ∧ |f o| ≤ R}
  have hs : IsCompact S := apTight_isCompact_lipschitz o K R
  refine ⟨S, hs, ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [Measure.map_apply (hU j) hs.isClosed.measurableSet.compl]
  refine (measure_mono (t := {ω | R < |U j ω o|}) ?_).trans (hR j)
  exact fun ω hω => lt_of_not_ge fun hw => hω ⟨hLip j ω, hw⟩

end FPPLattice
