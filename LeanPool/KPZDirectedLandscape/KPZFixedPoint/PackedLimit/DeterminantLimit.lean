/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.PackedLimit.CutoffAssembly
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryShift.Certification
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.PackedLimit.DiscreteFactors
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryShift.ShiftKernel
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.GapSeries
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.Perturbation
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.Coefficients
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit
import LeanPool.KPZDirectedLandscape.Fredholm.Conjugation.Diagonal

/-! Fredholm perturbation for the packed probabilities on their common tagged domain. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open KPZFixedPoint

private theorem continuum_hit_reward (h : FiniteWedge) (r : Positive) (x z v : ℝ)
    (w : h.sites → ℝ) :
    ((rootLeftFirstHit h z w).map (fun q => airyKernel r (x - q.1) q.2 v)).getD 0 =
      ∑ i : h.sites, hittingAiryIntegrand h true r x z v i w := by
  classical
  let X := fun j : h.sites => z + gridBrownian h.sites w j
  let S : Finset h.sitesᵒᵈ := Finset.univ.filter fun j => j.val ≤ 0 ∧ X j ≤ h.height j
  have hmem (i : h.sitesᵒᵈ) : i ∈ S ↔ i.val ≤ 0 ∧ X i ≤ h.height i := by
    change i ∈ Finset.univ.filter (fun j : h.sitesᵒᵈ => j.val ≤ 0 ∧ X j ≤ h.height j) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have he (i : h.sitesᵒᵈ) : mqrHitAt h true i z w ↔ i ∈ S ∧ ∀ j ∈ S, i ≤ j := by
    change (0 ≤ -i.val ∧ X i ≤ h.height i ∧
        (∀ j : h.sites, 0 ≤ -j.val → -j.val < -i.val → h.height j < X j)) ↔ _
    simp only [hmem, neg_nonneg, neg_lt_neg_iff]
    constructor
    · rintro ⟨hi, hXi, hprev⟩
      refine ⟨⟨hi, hXi⟩, fun j hj => ?_⟩
      change j.val ≤ i.val
      exact le_of_not_gt (fun hij => (hprev j hj.1 hij).not_ge hj.2)
    · rintro ⟨⟨hi, hXi⟩, hmax⟩
      refine ⟨hi, hXi, fun j hj hij => lt_of_not_ge ?_⟩
      intro hx
      exact hij.not_ge (hmax j ⟨hj, hx⟩)
  unfold rootLeftFirstHit
  let q (j : h.sitesᵒᵈ) : ℝ × ℝ := (-j.val, X j)
  change (((S.sort (· ≤ ·)).head?).map q |>.map
    (fun p => airyKernel r (x - p.1) p.2 v)).getD 0 =
      ∑ i : h.sites, hittingAiryIntegrand h true r x z v i w
  cases hs : (S.sort (· ≤ ·)).head? with
  | none =>
    have hS := (packed_sort_head_eq_none S).mp hs
    have hn (i : h.sites) : ¬mqrHitAt h true i z w := by
      intro hi
      have hh := (he i).mp hi |>.1
      rw [hS] at hh
      exact Finset.notMem_empty _ hh
    simp only [Option.map_none, Option.getD_none, mqrHittingAiryIntegrand_if, hn, ite_false,
      Finset.sum_const_zero]
  | some i =>
    have hib := (he i).mpr ((packed_sort_head_eq_some S i).mp hs)
    have hno (j : h.sites) (hj : j ≠ i) : ¬mqrHitAt h true j z w := by
      intro hh
      have hj' := (packed_sort_head_eq_some S j).mpr ((he j).mp hh)
      exact hj (Option.some.inj (hj'.symm.trans hs))
    let j : h.sites := OrderDual.ofDual i
    have hh : (∑ l : h.sites, hittingAiryIntegrand h true r x z v l w) =
        hittingAiryIntegrand h true r x z v j w := by
      refine Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)
      simp only [mqrHittingAiryIntegrand_if, hno l hl, ite_false]
    have hj : mqrHitAt h true j z w := hib
    rw [hh, mqrHittingAiryIntegrand_if, ite_eq_left hj]
    rfl

private theorem continuum_hit_eq {k m : ℕ} (h : PackedWedge k)
    (r : Positive) (ξ b : Fin m → ℝ) (u v : PackedLimitSite m)
    (hu : u ∈ Fredholm.thresholdSet b) (hv : v ∈ Fredholm.thresholdSet b) :
    let ξ' := fun i => ξ i + h.time 0
    let g := packedReflectionWedge h (h.time 0)
    packedLimitContinuumHit h r ξ u v =
      (∫ z, hittingAiryKernel g true r (-ξ' u.1) z u.2 * airyKernel r (ξ' v.1) z v.2) *
        (packedConjugatingWeight ξ u / packedConjugatingWeight ξ v) := by
  intro ξ' g
  let ν := gridGaussian g.sites
  let H := rootLeftFirstHit g
  let F : HitPoint → ℝ := fun p => continuumHittingFactor h r ξ p u *
    continuumFreeFactor h r ξ p.1 v
  let P := packedConjugatingWeight ξ
  obtain ⟨_, _, hi, _⟩ := packedHitEval_exponential_moment h r ξ b
  have hF : Measurable F := packedHitTail_eval_measurable (continuumHittingFactor h r ξ)
    (continuumFreeFactor h r ξ) (packedHitTail_continuum_hit_joint h r ξ)
    (packedHitTail_continuum_free_joint h r ξ) u v
  have he (z : ℝ) (w : g.sites → ℝ) :
      ((H z w).map (fun q => F (z, q))).getD 0 =
        (∑ i : g.sites, hittingAiryIntegrand g true r (-ξ' u.1) z u.2 i w) *
          (airyKernel r (ξ' v.1) z v.2 * (P u / P v)) := by
    rw [← continuum_hit_reward g r (-ξ' u.1) z u.2 w]
    cases hh : H z w with
    | none => simp [H] at hh; simp [hh]
    | some q =>
      have hh' : rootLeftFirstHit g z w = some q := hh
      rw [hh']
      simp only [Option.map_some, Option.getD_some, F, continuumHittingFactor, continuumFreeFactor]
      change P u * airyKernel r (-ξ' u.1 - q.1) q.2 u.2 *
        (airyKernel r (ξ' v.1) z v.2 / P v) = _
      ring
  change (∫ p, F p ∂hitPointMeasure ν H) = _
  rw [packedLimit_integral_hitMeasure ν H (measurable_rootLeftFirstHit_output g) F hF
    (hi u hu v hv).1]
  have hs (z : ℝ) :
      (∫ w, ∑ i : g.sites, hittingAiryIntegrand g true r (-ξ' u.1) z u.2 i w ∂ν) =
        hittingAiryKernel g true r (-ξ' u.1) z u.2 := by
    rw [integral_finsetSum _ (fun i _ => integrable_mqr_hittingAiryIntegrand g true r _ _ _ i)]
    rfl
  simp_rw [he, integral_mul_const, hs, ← mul_assoc]
  rw [integral_mul_const]

private noncomputable def polyUnits {m : ℕ} (ξ : Fin m → ℝ) (u : PackedLimitSite m) : ℝˣ :=
  Units.mk0 (packedConjugatingWeight ξ u) (packedConjugatingWeight_pos ξ u).ne'

private theorem conjugate_eval {m : ℕ} (ξ : Fin m → ℝ) (K : PackedLimitSite m → PackedLimitSite m
  → ℝ)
    (u v : PackedLimitSite m) :
    Fredholm.conjugate (polyUnits ξ) K u v =
      K u v * (packedConjugatingWeight ξ u / packedConjugatingWeight ξ v) := by
  unfold Fredholm.conjugate polyUnits
  simp only [Units.val_mk0, div_eq_mul_inv]
  ring

private theorem det_eq_threshold {m : ℕ} (b : Fin m → ℝ) [SigmaFinite (fredholmMeasure b)]
    (K L : Fredholm.Kernel ℝ (fredholmMeasure b))
    (h : ∀ u ∈ Fredholm.thresholdSet b, ∀ v ∈ Fredholm.thresholdSet b, K.val u v = L.val u v) :
    Fredholm.detOneSub K = Fredholm.detOneSub L := by
  unfold Fredholm.detOneSub
  apply tsum_congr
  intro n
  unfold Fredholm.term
  congr 1
  apply integral_congr_ae
  have hz : ∀ᵐ z ∂Fredholm.tupleMeasure (fredholmMeasure b) n,
      ∀ i, z i ∈ Fredholm.thresholdSet b := by
    rw [ae_all_iff]
    intro i
    exact Measure.tendsto_eval_ae_ae (i := i) (μ := fun _ : Fin n => fredholmMeasure b)
      (ae_restrict_mem (Fredholm.measurableSet_thresholdSet b))
  filter_upwards [hz] with z hz
  unfold Fredholm.minor
  congr 1
  ext i j
  exact h (z i) (hz i) (z j) (hz j)

private theorem det_rep_compare {m : ℕ} (b : Fin m → ℝ) [SigmaFinite (fredholmMeasure b)]
    (L K : Fredholm.Kernel ℝ (fredholmMeasure b)) {M N : ℝ}
    (hL : PackedLimitRep b L.val M) (hD : PackedLimitRep b (K.val - L.val) N) :
    |Fredholm.detOneSub K - Fredholm.detOneSub L| ≤ Real.exp M * (Real.exp N - 1) := by
  obtain ⟨Θ, s, f, hf, he, hm⟩ := hL
  obtain ⟨Ψ, t, d, hd, he', hn⟩ := hD
  let : MeasurableSpace Θ := s
  let : MeasurableSpace Ψ := t
  let μ := fredholmMeasure b
  let L' : Fredholm.Kernel ℝ μ :=
    ⟨rankOneKernel f, (rankOneKernel_admissible_and_abs_minor_le μ f hf).1⟩
  let K' : Fredholm.Kernel ℝ μ :=
    ⟨rankOneKernel (rankOneSumFamily f d), (rankOneKernel_admissible_and_abs_minor_le μ _
      (rankOneSumFamily_integrable hf hd)).1⟩
  have hKe : K'.val = rankOneKernel f + rankOneKernel d := rankOneSumFamily_kernel hf hd
  have hl : Fredholm.detOneSub L' = Fredholm.detOneSub L := by
    refine det_eq_threshold b L' L fun u hu v hv => ?_
    change rankOneKernel f u v = _
    rw [he]
    simp only [packedLimitCut, hu, hv, and_self, ite_true]
  have hk : Fredholm.detOneSub K' = Fredholm.detOneSub K := by
    refine det_eq_threshold b K' K fun u hu v hv => ?_
    rw [hKe, he, he']
    simp only [Pi.add_apply, Pi.sub_apply, packedLimitCut, hu, hv, and_self, ite_true]
    ring
  have hh := detOneSub_rankOne_difference_le μ f d hf hd L' K' rfl hKe
  change _ ≤ Real.exp (rankOneMass (fredholmMeasure b) f) *
    (Real.exp (rankOneMass (fredholmMeasure b) d) - 1) at hh
  rwa [hl, hk, hm, hn] at hh

private noncomputable def discreteHeatSum {k m : ℕ} (h : PackedWedge k) (ε r : Positive)
    (ξ b : Fin m → ℝ) (u v : PackedLimitSite m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, ∫ z,
    (discreteHeatFactors h ε r ξ b i j z).1 u * (discreteHeatFactors h ε r ξ b i j z).2 v

private noncomputable def continuumHeatSum {m : ℕ} (ξ : Fin m → ℝ)
    (u v : PackedLimitSite m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, ∫ z, (continuumHeatFactors ξ i j z).1 u * (continuumHeatFactors ξ i j
    z).2 v

private theorem heat_sum_reps {k m : ℕ} (h : PackedWedge k) (r : Positive) (ξ b : Fin m → ℝ) :
    let M := ∑ i : Fin m, ∑ j : Fin m, packedLimitHeatMass b (continuumHeatFactors ξ i j)
    let D := fun ε => ∑ i : Fin m, ∑ j : Fin m, packedLimitHeatError b
      (discreteHeatFactors h ε r ξ b i j) (continuumHeatFactors ξ i j)
    PackedLimitRep b (-continuumHeatSum ξ) M ∧
    (∀ᶠ ε in positiveAtZero, PackedLimitRep b (continuumHeatSum ξ - discreteHeatSum h ε r ξ b) (D
      ε)) ∧
    Tendsto D positiveAtZero (𝓝 0) := by
  intro M D
  let KL := fun i j (u v : PackedLimitSite m) =>
    -(∫ z, (continuumHeatFactors ξ i j z).1 u * (continuumHeatFactors ξ i j z).2 v)
  let KD := fun ε i j (u v : PackedLimitSite m) =>
    (∫ z, (continuumHeatFactors ξ i j z).1 u * (continuumHeatFactors ξ i j z).2 v) -
      ∫ z, (discreteHeatFactors h ε r ξ b i j z).1 u * (discreteHeatFactors h ε r ξ b i j z).2 v
  let ML := fun i j => packedLimitHeatMass b (continuumHeatFactors ξ i j)
  let MD := fun ε i j => packedLimitHeatError b
    (discreteHeatFactors h ε r ξ b i j) (continuumHeatFactors ξ i j)
  have hl : PackedLimitRep b (∑ i, ∑ j, KL i j) M :=
    packedLimitRep_sum b Finset.univ (fun i => ∑ j, KL i j) (fun i => ∑ j, ML i j) fun i _ =>
      packedLimitRep_sum b Finset.univ (KL i) (ML i) fun j _ => (packedLimit_heat_reps h r ξ b i
        j).1
  have hd : ∀ᶠ ε in positiveAtZero, ∀ i j, PackedLimitRep b (KD ε i j) (MD ε i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (packedLimit_heat_reps h r ξ b i j).2.1
  refine ⟨packedLimitRep_congr hl ?_, ?_, ?_⟩
  · intro u _ v _
    simp [KL, continuumHeatSum, Finset.sum_apply, ← Finset.sum_neg_distrib]
  · filter_upwards [hd] with ε hd
    have hh : PackedLimitRep b (∑ i, ∑ j, KD ε i j) (D ε) :=
      packedLimitRep_sum b Finset.univ (fun i => ∑ j, KD ε i j) (fun i => ∑ j, MD ε i j) fun i _ =>
        packedLimitRep_sum b Finset.univ (KD ε i) (MD ε i) fun j _ => hd i j
    refine packedLimitRep_congr hh fun u _ v _ => ?_
    simp [KD, continuumHeatSum, discreteHeatSum, Finset.sum_apply, Finset.sum_sub_distrib]
  · simpa only [D, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => (packedLimit_heat_reps h r ξ b i j).2.2 :
          Tendsto D positiveAtZero (𝓝 (∑ _ : Fin m, ∑ _ : Fin m, (0 : ℝ))))

private theorem continuum_conjugate {k m : ℕ} (h : PackedWedge k)
    (r : Positive) (ξ b : Fin m → ℝ) (u v : PackedLimitSite m)
    (hu : u ∈ Fredholm.thresholdSet b) (hv : v ∈ Fredholm.thresholdSet b) :
    Fredholm.conjugate (polyUnits ξ) (oneSidedPackedKernel h 0 r ξ) u v =
      packedLimitContinuumHit h r ξ u v - continuumHeatSum ξ u v := by
  rw [conjugate_eval, continuum_hit_eq h r ξ b u v hu hv, continuumHeatSum,
    packedLimit_continuumHeat_sum, oneSidedPackedKernel_shift, oneSidedPackedKernel]
  simp only [add_lt_add_iff_right]
  split_ifs with hp
  · have hh : (ξ v.1 + h.time 0) - (ξ u.1 + h.time 0) = ξ v.1 - ξ u.1 := by ring
    simp only [hh, sub_mul]
  · ring

private theorem discrete_conjugate {k m : ℕ} (h : PackedWedge k) (ε r : Positive)
    (ξ b : Fin m → ℝ) (labels : Fin m ↪ Fin (packedSites h ε).card)
    (hl : ∀ i, ((labels i).val : ℤ) + 1 = observationLabel h ε r (ξ i) (b i))
    (ho : ∀ i j, labels j < labels i ↔ ξ i < ξ j)
    (u v : PackedLimitSite m)
    (hi : Integrable (fun p => packedHittingFactor h ε r ξ b p u * packedFreeFactor h ε r ξ b p.1 v)
      (packedHitMeasure h ε)) :
    Fredholm.conjugate (polyUnits ξ) (packedEmbeddedKernel h ε r ξ b labels) u v =
      packedLimitDiscreteHit h ε r ξ b u v - discreteHeatSum h ε r ξ b u v := by
  rw [conjugate_eval, packedLimitDiscreteHit, packedLimit_discreteHit_integral h ε r ξ b labels hl u
    v hi,
    discreteHeatSum, packedLimit_discreteHeat_sum h ε r ξ b labels hl ho, packedEmbeddedKernel,
    hittingKernel]
  ring

theorem packed_one_sided_limit_of_inputs
    (h_packedHit_core_coupling :
      ∀ {k m : ℕ} (h : PackedWedge k)
        (r : Positive) (ξ b : Fin m → ℝ) (R η : ℝ) (_hR : 0 < R) (_hη : 0 < η)
        (_hnull : continuumHitMeasure h (frontier (hitCore R)) = 0),
        let μ := fredholmMeasure b
        ∀ᶠ ε in positiveAtZero, ∃ ν : Measure ((Unit ⊕ HitPoint) × (Unit ⊕ HitPoint)),
          IsFiniteMeasure ν ∧
          ((ν.map Prod.fst).restrict (range (Sum.inr : HitPoint → Unit ⊕ HitPoint))) =
            ((packedHitMeasure h ε).restrict (hitCore R)).map Sum.inr ∧
          ((ν.map Prod.snd).restrict (range (Sum.inr : HitPoint → Unit ⊕ HitPoint))) =
            ((continuumHitMeasure h).restrict (hitCore R)).map Sum.inr ∧
          let A := fun p : (Unit ⊕ HitPoint) =>
            Sum.elim (fun _ => 0) (packedHittingFactor h ε r ξ b) p
          let B := fun p : (Unit ⊕ HitPoint) =>
            Sum.elim (fun _ => 0) (fun q => packedFreeFactor h ε r ξ b q.1) p
          let a := fun p : (Unit ⊕ HitPoint) =>
            Sum.elim (fun _ => 0) (continuumHittingFactor h r ξ) p
          let c := fun p : (Unit ⊕ HitPoint) =>
            Sum.elim (fun _ => 0) (fun q => continuumFreeFactor h r ξ q.1) p
          let mass := fun p : (Unit ⊕ HitPoint) × (Unit ⊕ HitPoint) =>
            factorL2 μ (A p.1 - a p.2) * factorL2 μ (B p.1) +
              factorL2 μ (a p.2) * factorL2 μ (B p.1 - c p.2)
          Integrable mass ν ∧ (∫ p, mass p ∂ν) ≤ η)
    {k m : ℕ} (h : PackedWedge k) (t : Positive)
    (ξ a : Fin m → ℝ) (hξ : Function.Injective ξ) :
    letI : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
    Tendsto (fun ε => packedCdf h ε t ξ a) KPZFixedPoint.positiveAtZero
      (𝓝 (Fredholm.detOneSub ⟨KPZFixedPoint.oneSidedPackedKernel h 0 t ξ,
        KPZFixedPoint.isAdmissible_oneSidedPackedKernel h t ξ a hξ⟩)) := by
  let μ := fredholmMeasure a
  let : SigmaFinite μ := Fredholm.sigmaFinite_fredholmMeasure a
  let L₀ : Fredholm.Kernel ℝ μ :=
    ⟨oneSidedPackedKernel h 0 t ξ, isAdmissible_oneSidedPackedKernel h t ξ a hξ⟩
  let L : Fredholm.Kernel ℝ μ :=
    ⟨Fredholm.conjugate (polyUnits ξ) L₀.val,
      (Fredholm.isAdmissible_conjugate_iff (polyUnits ξ) L₀.val).mpr L₀.property⟩
  have hdL : Fredholm.detOneSub L = Fredholm.detOneSub L₀ :=
    Fredholm.detOneSub_conjugate (polyUnits ξ) L₀
  let MH := ∫ p, continuumHitNorm h t ξ a p ∂continuumHitMeasure h
  let MT := ∑ i : Fin m, ∑ j : Fin m, packedLimitHeatMass a (continuumHeatFactors ξ i j)
  let M := MH + MT
  let D := fun ε => ∑ i : Fin m, ∑ j : Fin m, packedLimitHeatError a
    (discreteHeatFactors h ε t ξ a i j) (continuumHeatFactors ξ i j)
  have ht := heat_sum_reps h t ξ a
  obtain ⟨hheat, hheatDiff, hheatLim⟩ := ht
  have hL : PackedLimitRep a L.val M :=
    packedLimitRep_congr (packedLimitRep_add (packedLimit_continuumHit_rep h t ξ a) hheat)
      (fun u hu v hv => by
        change packedLimitContinuumHit h t ξ u v + -continuumHeatSum ξ u v = _
        rw [← sub_eq_add_neg, ← continuum_conjugate h t ξ a u v hu hv])
  let B := fun z : ℝ => Real.exp M * (Real.exp z - 1)
  have hB : Tendsto B (𝓝 0) (𝓝 0) := by
    have hc : Continuous B := continuous_const.mul (Real.continuous_exp.sub continuous_const)
    have hh : Tendsto B (𝓝 0) (𝓝 (B 0)) := hc.continuousAt
    simpa only [B, Real.exp_zero, sub_self, mul_zero] using hh
  obtain ⟨_, _, _, hEval⟩ := packedHitEval_exponential_moment h t ξ a
  apply Metric.tendsto_nhds.mpr
  intro ρ hρ
  have hb : ∀ᶠ z in 𝓝 (0 : ℝ), B z < ρ := hB.eventually_lt_const hρ
  obtain ⟨η, hη, hηB⟩ := Metric.mem_nhds_iff.mp hb
  have hD : ∀ᶠ ε in positiveAtZero, D ε < η / 2 :=
    hheatLim.eventually_lt_const (half_pos hη)
  have hh := packedLimit_hit_difference h_packedHit_core_coupling h t ξ a (η / 2) (half_pos hη)
  filter_upwards [packed_labels_eventually_reversed h t ξ a hξ, hEval, hh, hheatDiff, hD]
    with ε hlabels hEval hh htDiff hD
  obtain ⟨labels, hl, ho⟩ := hlabels
  obtain ⟨hK₀, hCdf⟩ := packedCdf_eq_embedded_det h ε t ξ a labels hl
  obtain ⟨N, hN, hhit⟩ := hh
  let K₀ : Fredholm.Kernel ℝ μ := ⟨packedEmbeddedKernel h ε t ξ a labels, hK₀⟩
  let K : Fredholm.Kernel ℝ μ :=
    ⟨Fredholm.conjugate (polyUnits ξ) K₀.val,
      (Fredholm.isAdmissible_conjugate_iff (polyUnits ξ) K₀.val).mpr K₀.property⟩
  have hdK : Fredholm.detOneSub K = Fredholm.detOneSub K₀ :=
    Fredholm.detOneSub_conjugate (polyUnits ξ) K₀
  have hRep : PackedLimitRep a (K.val - L.val) (N + D ε) := by
    refine packedLimitRep_congr (packedLimitRep_add hhit htDiff) ?_
    intro u hu v hv
    change (packedLimitDiscreteHit h ε t ξ a u v - packedLimitContinuumHit h t ξ u v) +
      (continuumHeatSum ξ u v - discreteHeatSum h ε t ξ a u v) =
      Fredholm.conjugate (polyUnits ξ) (packedEmbeddedKernel h ε t ξ a labels) u v -
        Fredholm.conjugate (polyUnits ξ) (oneSidedPackedKernel h 0 t ξ) u v
    rw [discrete_conjugate h ε t ξ a labels hl ho u v (hEval u hu v hv).1,
      continuum_conjugate h t ξ a u v hu hv]
    ring
  have hbound := det_rep_compare a L K hL hRep
  have hzero := packedLimitRep_nonneg hRep
  have hsmall : N + D ε ∈ Metric.ball 0 η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hzero]
    linarith only [hN, hD]
  change dist (packedCdf h ε t ξ a) (Fredholm.detOneSub L₀) < ρ
  rw [Real.dist_eq, hCdf, ← hdK, ← hdL]
  exact hbound.trans_lt (hηB hsmall)

end KPZDirectedLandscape.TASEP
