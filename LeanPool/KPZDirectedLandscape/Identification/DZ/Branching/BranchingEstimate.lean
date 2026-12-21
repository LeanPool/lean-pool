/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Steps

import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.Asymptotics
import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.CellBound
import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.ColumnMixture
import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.HorizonPath
import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.Profiles
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepHorizon
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepProb

/-!
# Dauvergne–Zhang Proposition 3.11 (the branching-point estimate)

`branchingEstimate_of_stationaryHorizonInvariance` proves DZ (arXiv:2412.13032) Proposition 3.11
for every pre-landscape from DZ Theorem 2.9, for a DOV law `P` satisfying `MarginalFact P`. The
density input of DZ Lemma 2.8 enters through the proved mixture form (`Dau24/Mixture/DZForm.lean`).
`branchingStepStatement_holds` is the step of the uniqueness skeleton; its bounded-density premise
is
not used. The estimate bounds from below the outer measure of an event not shown to be measurable;
consumers pass to a measurable superset.

With `T = -log r`, the nonempty event `A_i ∩ A_j ∩ D_{ij} ≠ ∅` is covered, off the growth and shape
events of probability `1 - O(e^{-cT²})`, by `O(r^{-2/3})` grid cells, each of probability
`O(r^{4/3 + δ/3} log^{66} r)` (`branchCell_prob_le`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZIdentification.DZ.Branching

open KPZDirectedLandscape KPZDirectedLandscape.Brownian KPZIdentification.Existence
  KPZIdentification.Transport PathLaws.DL.Draft

private theorem scaleErr_eq (T : ℝ) :
    Real.log (Real.exp (-T)) ^ 10 * Real.exp (-T) ^ ((1 : ℝ) / 3) = scaleErr T := by
  rw [Real.log_exp, ← Real.exp_mul, (by decide : Even 10).neg_pow]
  unfold scaleErr
  congr 2
  ring

private theorem scaleMesh_eq (T : ℝ) :
    Real.log (Real.exp (-T)) ^ 10 * Real.exp (-T) ^ ((2 : ℝ) / 3) = scaleMesh T := by
  rw [Real.log_exp, ← Real.exp_mul, (by decide : Even 10).neg_pow]
  unfold scaleMesh
  congr 2
  ring

/-- The bad event for the pair `(i, j)`. -/
private def badEvent {k : ℕ} (y : Fin k → ℝ) {s t : ℝ} (hs : 0 < s) (ht : t < 1) (r : ℝ)
    (i j : Fin k) : Set ((Fin k → C(ℝ, ℝ)) × Field × Field) :=
  {ω | (branchA (compFromZero (ω.1 i) ω.2.1 hs) ω.2.2 ht (y i) r ∩
    branchA (compFromZero (ω.1 j) ω.2.1 hs) ω.2.2 ht (y j) r ∩
    branchD (compFromZero (ω.1 i) ω.2.1 hs) (compFromZero (ω.1 j) ω.2.1 hs) r).Nonempty}

private theorem badEvent_symm {k : ℕ} (y : Fin k → ℝ) {s t : ℝ} (hs : 0 < s) (ht : t < 1) (r : ℝ)
    (i j : Fin k) : badEvent y hs ht r i j = badEvent y hs ht r j i := by
  have hD (H H' : ℝ → ℝ) : branchD H H' r = branchD H' H r := by
    unfold branchD
    congr 1
    ext x
    refine forall₂_congr fun ε _ => exists_congr fun z => and_congr_right fun _ => not_congr ?_
    constructor <;> intro h <;> linarith
  ext ω
  simp only [badEvent, mem_ofPred_eq]
  rw [hD, inter_comm (branchA (compFromZero (ω.1 i) ω.2.1 hs) ω.2.2 ht (y i) r)]

/-- A column of a pre-landscape has the shape bound with constant `T²` up to `O(e^{-δT³})`. -/
private theorem column_good_le {μ : FieldLaw} {cS δS : ℝ}
    (hS : ∀ ρ : ℝ, 0 < ρ → ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∀ y b : ℝ,
      (μ : Measure Field) {M | ¬ TailStepMGood ρ s t y b M} ≤
        ENNReal.ofReal (cS * Real.exp (-δS * ρ ^ ((3 : ℝ) / 2))))
    (hcS : 0 < cS) {c T : ℝ} (hc : 0 ≤ c) (hcδ : c ≤ δS) (hT : 1 < T) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < 1) (y : ℝ) :
    (μ : Measure Field).real {M | ¬ TailStepColGood (T ^ 2) t y (fieldColumn t 1 ht y M)} ≤
      cS * Real.exp (-(c * T ^ 2)) := by
  have hT0 : 0 < T := by linarith
  have h := hS (T ^ 2) (by positivity) t 1 ht0 ht le_rfl y 0
  have hpow : (T ^ 2 : ℝ) ^ ((3 : ℝ) / 2) = T ^ 3 := by
    rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT0.le, ← Real.rpow_natCast T 3]
    norm_num
  rw [hpow] at h
  have h1 : (μ : Measure Field).real
      {M | ¬ TailStepColGood (T ^ 2) t y (fieldColumn t 1 ht y M)} ≤
        cS * Real.exp (-δS * T ^ 3) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono ?_).trans h)
    intro M hM
    exact fun hgood => hM (hgood.1 ht)
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hcS.le)
  have h2 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ hT.le (by norm_num)
  have h3 : c * T ^ 2 ≤ δS * T ^ 3 :=
    mul_le_mul hcδ h2 (sq_nonneg T) (hc.trans hcδ)
  linarith

/-- Grid points stay in `[-2T³, 2T³]`. -/
private theorem abs_gridPoint_le {T w : ℝ} (hT : 1 < T) (hw : 0 < w) (hw1 : 5 * w ≤ 1) {n : ℕ}
    (hn : n < ⌊2 * T ^ 3 / w + 2⌋₊ + 1) : |gridPoint (T ^ 3) w n| ≤ 2 * T ^ 3 := by
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT.le
  have h1 : (n : ℝ) ≤ 2 * T ^ 3 / w + 2 :=
    (Nat.cast_le.2 (Nat.lt_succ_iff.1 hn)).trans (Nat.floor_le (by positivity))
  have h2 : (n : ℝ) * w ≤ 2 * T ^ 3 + 2 * w := by
    have := mul_le_mul_of_nonneg_right h1 hw.le
    rwa [add_mul, div_mul_cancel₀ _ hw.ne'] at this
  have h3 : 0 ≤ (n : ℝ) * w := by positivity
  unfold gridPoint
  rw [abs_le]
  constructor <;> nlinarith

/-- **DZ Proposition 3.11 (branching-point estimate)** from DZ Theorem 2.9, with no density
hypothesis. -/
theorem branchingEstimate_of_stationaryHorizonInvariance
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) (hSH : StationaryHorizonInvarianceStatement P) :
    BranchingEstimateStatement P := by
  intro μ hμ k a ha y θ hθ _
  obtain ⟨δ, C₀, hδ, hδ1, hC₀, hcell⟩ := branchCell_prob_le
  obtain ⟨K, cK, κ, hK, hcK, hκ, hmix⟩ := exists_column_mixture hP hM hθ
  obtain ⟨α, CH, cH, hα, hcH, hH⟩ := tailStep_horizon_tail ha
  obtain ⟨cS, δS, hcS, hδS, hS⟩ := tailStep_good_tails hP hM hμ
  set Y := ∑ i, |y i| + ∑ i, |a i|
  have hY : 0 ≤ Y := by positivity
  have hyY (i : Fin k) : |y i| ≤ Y :=
    (Finset.single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have haY (i : Fin k) : |a i| ≤ Y :=
    (Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  set c := min (min cK (1 / 45)) (min cH δS)
  have hc : 0 < c := lt_min (lt_min hcK (by norm_num)) (lt_min hcH hδS)
  have hccK : c ≤ cK := (min_le_left _ _).trans (min_le_left _ _)
  have hcc : c ≤ 1 / 45 := (min_le_left _ _).trans (min_le_right _ _)
  have hccH : c ≤ cH := (min_le_right _ _).trans (min_le_left _ _)
  have hcδ : c ≤ δS := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((eventually_branch_scales κ Y hκ.le hY).and
    ((eventually_branch_sum hδ hδ1 hc hcc hK.le hC₀.le K (|CH| + 2 * cS) hK.le (by positivity)).and
      (eventually_branch_localized hθ α Y hα hY)))
  refine ⟨δ / 6, by positivity, Real.exp (-T₀), Real.exp_pos _, ?_⟩
  intro r hr hrr s hs hsr
  obtain ⟨T, rfl⟩ : ∃ T, r = Real.exp (-T) := ⟨-Real.log r, by rw [neg_neg, Real.exp_log hr]⟩
  have hTT : T₀ ≤ T := by have := Real.exp_lt_exp.1 hrr; linarith
  obtain ⟨⟨hT, he1, hDe, hYD, hw1, hDw, hκT⟩, hsum, hloc⟩ := hT₀ T hTT
  have hs0 : 0 < s := hθ.trans_le hs
  have hs1 : s ≤ 1 := by linarith
  set t := s + Real.exp (-T)
  have ht : t < 1 := hsr.trans_lt (by linarith)
  have ht0 : 0 ≤ t := by positivity
  have hT0 : 0 < T := by linarith
  set e := scaleErr T
  set w := scaleMesh T
  have he : 0 < e := by simp only [e]; unfold scaleErr; positivity
  have hw : 0 < w := by simp only [w]; unfold scaleMesh; positivity
  set N := ⌊2 * T ^ 3 / w + 2⌋₊ + 1
  set ν := tripleLaw a P μ
  have hνp : IsProbabilityMeasure ν := by simp only [ν, tripleLaw]; infer_instance
  -- It suffices to bound the bad event for ordered pairs.
  suffices hpair : ∀ i j : Fin k, i < j →
      ν.real (badEvent y hs0 ht (Real.exp (-T)) i j) < Real.exp (-((2 / 3 + δ / 6) * T)) by
    intro i j hij
    have hb : ν.real (badEvent y hs0 ht (Real.exp (-T)) i j) <
        Real.exp (-((2 / 3 + δ / 6) * T)) := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hpair i j h
      · rw [badEvent_symm]; exact hpair j i h
    have hrpow : Real.exp (-T) ^ ((2 : ℝ) / 3 + δ / 6) = Real.exp (-((2 / 3 + δ / 6) * T)) := by
      rw [← Real.exp_mul]; ring_nf
    have hcover := measureReal_union_le (μ := ν) (badEvent y hs0 ht (Real.exp (-T)) i j)
      (badEvent y hs0 ht (Real.exp (-T)) i j)ᶜ
    rw [union_compl_self, probReal_univ] at hcover
    have hgood : (badEvent y hs0 ht (Real.exp (-T)) i j)ᶜ = {ω |
        branchA (compFromZero (ω.1 i) ω.2.1 hs0) ω.2.2 ht (y i) (Real.exp (-T)) ∩
          branchA (compFromZero (ω.1 j) ω.2.1 hs0) ω.2.2 ht (y j) (Real.exp (-T)) ∩
          branchD (compFromZero (ω.1 i) ω.2.1 hs0) (compFromZero (ω.1 j) ω.2.1 hs0)
            (Real.exp (-T)) = ∅} := by
      ext ω
      exact not_nonempty_iff_eq_empty
    rw [hgood] at hcover
    rw [hrpow]
    linarith
  intro i j hij
  refine lt_of_le_of_lt ?_ hsum
  -- The random continuous paths, and the canonical coordinates of the pair.
  obtain ⟨Hc, hHcm, hHcae, hHclaw⟩ := exists_horizonPath hP hSH ha hs0 hs1
  set ν₀ := (horizonLaw a).prod (dovFieldLaw P : Measure Field)
  have hassoc : MeasurePreserving (fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field =>
      ((ω.1, ω.2.1), ω.2.2)) ν (ν₀.prod (μ : Measure Field)) :=
    (measurePreserving_prodAssoc (horizonLaw a) (dovFieldLaw P : Measure Field)
      (μ : Measure Field)).symm MeasurableEquiv.prodAssoc
  have hfst : MeasurePreserving (fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => (ω.1, ω.2.1)) ν ν₀ :=
    measurePreserving_fst.comp hassoc
  have hsnd : MeasurePreserving (fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => ω.2.2) ν
      (μ : Measure Field) := by
    have h := (measurePreserving_snd (μ := ν₀) (ν := (μ : Measure Field))).comp hassoc
    exact h
  have hHc : MeasurePreserving Hc ν₀ (horizonLaw a) := ⟨hHcm, hHclaw⟩
  have hsel : MeasurePreserving (fun R : Fin k → C(ℝ, ℝ) => (R i, R j)) (horizonLaw a)
      (((brownianLaw 2 (a i) : Measure C(ℝ, ℝ)).prod
        (brownianLaw 2 (a j) : Measure C(ℝ, ℝ))).map horizonPair) :=
    ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), horizonLaw_map_pair ha hij⟩
  have : IsProbabilityMeasure (((brownianLaw 2 (a i) : Measure C(ℝ, ℝ)).prod
      (brownianLaw 2 (a j) : Measure C(ℝ, ℝ))).map horizonPair) :=
    ⟨by rw [Measure.map_apply measurable_horizonPair MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  let Φ : (Fin k → C(ℝ, ℝ)) × Field × Field → Field × (C(ℝ, ℝ) × C(ℝ, ℝ)) :=
    fun ω => (ω.2.2, (Hc (ω.1, ω.2.1) i, Hc (ω.1, ω.2.1) j))
  have hΦ : MeasurePreserving Φ ν ((μ : Measure Field).prod
      (((brownianLaw 2 (a i) : Measure C(ℝ, ℝ)).prod
        (brownianLaw 2 (a j) : Measure C(ℝ, ℝ))).map horizonPair)) :=
    Measure.measurePreserving_swap.comp
      (((hsel.comp hHc).prod (MeasurePreserving.id (μ : Measure Field))).comp hassoc)
  set f : Fin k → Field → C(ℝ, ℝ) := fun i => fieldColumn t 1 ht (y i)
  have hf (i : Fin k) : Measurable (f i) := measurable_fieldColumn t 1 ht (y i)
  let cellSet : ℕ → Set (Field × (C(ℝ, ℝ) × C(ℝ, ℝ))) := fun n =>
    {q | ((f i q.1, f j q.1), q.2) ∈ branchCell (gridPoint (T ^ 3) w n) (5 * w) e}
  have hcellm (n : ℕ) : MeasurableSet (cellSet n) :=
    ((((hf i).comp measurable_fst).prodMk ((hf j).comp measurable_fst)).prodMk measurable_snd)
      (measurableSet_branchCell _ _ _)
  let E₀ := (fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field => (ω.1, ω.2.1)) ⁻¹'
    (Hc ⁻¹' tailStepHorizonBad α (T ^ 2))
  let E : Fin k → Set ((Fin k → C(ℝ, ℝ)) × Field × Field) := fun i =>
    (fun ω => ω.2.2) ⁻¹' {M | ¬ TailStepColGood (T ^ 2) t (y i) (f i M)}
  have hincl : ν (badEvent y hs0 ht (Real.exp (-T)) i j) ≤
      ν (E₀ ∪ (E i ∪ (E j ∪ ⋃ n ∈ Finset.range N, Φ ⁻¹' cellSet n))) := by
    refine measure_mono_ae ?_
    filter_upwards [hfst.quasiMeasurePreserving.ae hHcae] with ω hω hbad
    by_contra hcon
    have h0 : ω ∉ E₀ := fun h => hcon (Or.inl h)
    have h1 : ω ∉ E i := fun h => hcon (Or.inr (Or.inl h))
    have h2 : ω ∉ E j := fun h => hcon (Or.inr (Or.inr (Or.inl h)))
    have h3 : ω ∉ ⋃ n ∈ Finset.range N, Φ ⁻¹' cellSet n := fun h =>
      hcon (Or.inr (Or.inr (Or.inr h)))
    have loc (l : Fin k) (hl : ω ∉ E l) := by
      refine hloc (Hc (ω.1, ω.2.1) l) (f l ω.2.2) t (y l) ht0 hsr (hyY l) ?_ (fun x => ?_)
        (not_not.1 hl)
      · by_contra h; exact h0 ⟨l, Or.inl h⟩
      · by_contra h; exact h0 ⟨l, Or.inr ⟨x, not_le.1 h⟩⟩
    have hbad' : (branchA (compFromZero (ω.1 i) ω.2.1 hs0) ω.2.2 ht (y i) (Real.exp (-T)) ∩
        branchA (compFromZero (ω.1 j) ω.2.1 hs0) ω.2.2 ht (y j) (Real.exp (-T)) ∩
        branchD (compFromZero (ω.1 i) ω.2.1 hs0) (compFromZero (ω.1 j) ω.2.1 hs0)
          (Real.exp (-T))).Nonempty := hbad
    unfold branchA branchD at hbad'
    rw [scaleErr_eq, scaleMesh_eq] at hbad'
    obtain ⟨n, hn, hmem⟩ := exists_branchCell (f₁ := f i ω.2.2) (f₂ := f j ω.2.2) hw (hω i) (hω j)
      (loc i h1).1 (loc j h2).1 (loc i h1).2 hbad'
    exact h3 (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hn)) hmem)
  -- The probabilities.
  have hT2 : 0 < T ^ 2 := by positivity
  have b₀ : ν.real E₀ ≤ |CH| * Real.exp (-(c * T ^ 2)) := by
    have hm : MeasurableSet (tailStepHorizonBad (k := k) α (T ^ 2)) :=
      measurableSet_tailStepHorizonBad _ _
    rw [measureReal_def, hfst.measure_preimage (hHcm hm).nullMeasurableSet,
      hHc.measure_preimage hm.nullMeasurableSet]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hH _ hT2).trans
      (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    exact neg_le_neg (mul_le_mul_of_nonneg_right hccH hT2.le)
  have bE (l : Fin k) : ν.real (E l) ≤ cS * Real.exp (-(c * T ^ 2)) := by
    have hm : MeasurableSet {M | ¬ TailStepColGood (T ^ 2) t (y l) (f l M)} :=
      (hf l) (isClosed_tailStepColGood (T ^ 2) t (y l)).measurableSet.compl
    rw [measureReal_def, hsnd.measure_preimage hm.nullMeasurableSet]
    exact column_good_le (fun ρ hρ => (hS ρ hρ).2) hcS hc.le hcδ hT ht0 ht (y l)
  have bcell (n : ℕ) (hn : n ∈ Finset.range N) : ν.real (Φ ⁻¹' cellSet n) ≤
      (2 + 2 * K) * (4 * Real.exp (-(e ^ 2 / (9 * (5 * w))))) +
        4 * K * (K * Real.exp (-(c * T ^ 2))) + K * (6 * e) ^ 100 +
          K * C₀ * ((6 * e) ^ 4 * (6 * e) ^ δ * (T ^ 4) ^ 4) := by
    set z := gridPoint (T ^ 3) w n
    have hz : |z| ≤ 2 * T ^ 3 := abs_gridPoint_le hT hw hw1 (Finset.mem_range.1 hn)
    have tail {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (l : Fin k)
        (h : ∀ u : ℝ, 0 ≤ u → ρ {σ | κ * (u + |y l| + |z|) < |σ|} ≤
          ENNReal.ofReal (K * Real.exp (-(cK * u)))) :
        ρ.real {σ | T ^ 4 < |σ|} ≤ K * Real.exp (-(c * T ^ 2)) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono fun σ hσ => ?_).trans ((h (T ^ 2) hT2.le).trans
          (ENNReal.ofReal_le_ofReal ?_)))
      · refine lt_of_le_of_lt (le_trans ?_ hκT) hσ
        have := hyY l
        gcongr
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (neg_le_neg (mul_le_mul_of_nonneg_right hccK hT2.le))) hK.le
    obtain ⟨ρ₁, hρ₁, ht₁, hd₁⟩ := hmix μ hμ t ht ht0 hsr (y i) z
    obtain ⟨ρ₂, hρ₂, ht₂, hd₂⟩ := hmix μ hμ t ht ht0 hsr (y j) z
    rw [measureReal_def, hΦ.measure_preimage (hcellm n).nullMeasurableSet]
    exact hcell (μ : Measure Field) (f i) (f j) ρ₁ ρ₂ K (a i) (a j) (T ^ 4) (5 * w) e _ z (hf i)
      (hf j) hK.le hd₁ hd₂ (ha hij) (one_lt_pow₀ hT (by norm_num)) he he1 hDe
      ((haY i).trans hYD) ((haY j).trans hYD) (by positivity) hw1 hDw (tail i ht₁) (tail j ht₂)
  have htot : ν.real (badEvent y hs0 ht (Real.exp (-T)) i j) ≤
      ν.real (E₀ ∪ (E i ∪ (E j ∪ ⋃ n ∈ Finset.range N, Φ ⁻¹' cellSet n))) :=
    ENNReal.toReal_mono (measure_ne_top _ _) hincl
  have u1 := measureReal_union_le (μ := ν) E₀ (E i ∪ (E j ∪ ⋃ n ∈ Finset.range N, Φ ⁻¹' cellSet n))
  have u2 := measureReal_union_le (μ := ν) (E i) (E j ∪ ⋃ n ∈ Finset.range N, Φ ⁻¹' cellSet n)
  have u3 := measureReal_union_le (μ := ν) (E j) (⋃ n ∈ Finset.range N, Φ ⁻¹' cellSet n)
  have u4 := (measureReal_biUnion_finset_le (μ := ν) (Finset.range N)
    fun n => Φ ⁻¹' cellSet n).trans (Finset.sum_le_sum bcell)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at u4
  have b1 := bE i
  have b2 := bE j
  have e0 : (|CH| + 2 * cS) * Real.exp (-(c * T ^ 2)) = |CH| * Real.exp (-(c * T ^ 2)) +
      cS * Real.exp (-(c * T ^ 2)) + cS * Real.exp (-(c * T ^ 2)) := by ring
  rw [e0]
  linarith

/-- **[U10]** DZ Proposition 3.11 as a step of the uniqueness skeleton. The bounded-density premise
is not used. -/
theorem branchingStepStatement_holds : BranchingStepStatement :=
  fun P hP hM hSH _ => branchingEstimate_of_stationaryHorizonInvariance P hP hM hSH

end KPZIdentification.DZ.Branching

end
