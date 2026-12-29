/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.SumFamilies
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.HitEvaluations
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.UniformCutoff
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.ShiftedBounds
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.HitMesh
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.CompactContinuum
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.PackedEnvelope
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Rank-one certificates with zero extension from the strict threshold domain. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZDirectedLandscape.TASEP

open KPZFixedPoint

open Classical in
/-- An observation label together with its continuous height coordinate. -/
abbrev PackedLimitSite (m : ℕ) := Fin m × ℝ

open Classical in
/-- Cut both variables of the kernel to the Fredholm threshold region. -/
noncomputable def packedLimitCut {m : ℕ} (b : Fin m → ℝ)
    (K : PackedLimitSite m → PackedLimitSite m → ℝ) :
    PackedLimitSite m → PackedLimitSite m → ℝ :=
  fun u v => if u ∈ Fredholm.thresholdSet b ∧ v ∈ Fredholm.thresholdSet b then K u v else 0

open Classical in
/-- A thresholded kernel with an integrable rank-one representation of mass at most `M`. -/
def PackedLimitRep {m : ℕ} (b : Fin m → ℝ) (K : PackedLimitSite m → PackedLimitSite m → ℝ)
    (M : ℝ) : Prop :=
  ∃ (Θ : Type) (s : MeasurableSpace Θ) (f : @RankOneFamily (PackedLimitSite m) Θ s),
    @RankOneIntegrable (PackedLimitSite m) Θ _ s (fredholmMeasure b) f ∧
      @rankOneKernel _ Θ s f = packedLimitCut b K ∧
      @rankOneMass _ Θ _ s (fredholmMeasure b) f = M

open Classical in
theorem packedLimitRep_congr {m : ℕ} {b : Fin m → ℝ}
    {K L : PackedLimitSite m → PackedLimitSite m → ℝ} {M : ℝ}
    (h : PackedLimitRep b K M)
    (he : ∀ u ∈ Fredholm.thresholdSet b, ∀ v ∈ Fredholm.thresholdSet b, K u v = L u v) :
    PackedLimitRep b L M := by
  obtain ⟨Θ, s, f, hf, hk, hm⟩ := h
  refine ⟨Θ, s, f, hf, hk.trans ?_, hm⟩
  funext u v
  unfold packedLimitCut
  split
  · rename_i h
    exact he u h.1 v h.2
  · rfl

open Classical in
theorem packedLimitRep_add {m : ℕ} {b : Fin m → ℝ}
    {K L : PackedLimitSite m → PackedLimitSite m → ℝ} {M N : ℝ}
    (hK : PackedLimitRep b K M) (hL : PackedLimitRep b L N) :
    PackedLimitRep b (K + L) (M + N) := by
  obtain ⟨Θ, s, f, hf, hk, hm⟩ := hK
  obtain ⟨Ψ, t, g, hg, hl, hn⟩ := hL
  let : MeasurableSpace Θ := s
  let : MeasurableSpace Ψ := t
  refine ⟨Θ ⊕ Ψ, inferInstance, rankOneSumFamily f g, rankOneSumFamily_integrable hf hg,
    (rankOneSumFamily_kernel hf hg).trans ?_, (rankOneSumFamily_mass hf hg).trans (by rw [hm, hn])⟩
  rw [hk, hl]
  funext u v
  simp only [Pi.add_apply, packedLimitCut]
  split <;> simp only [zero_add]

open Classical in
theorem packedLimitRep_zero {m : ℕ} (b : Fin m → ℝ) :
    PackedLimitRep b 0 0 := by
  let f : RankOneFamily (PackedLimitSite m) Unit := ⟨0, 0, 0⟩
  refine ⟨Unit, inferInstance, f, ?_, ?_, ?_⟩
  · refine ⟨inferInstanceAs (SigmaFinite (0 : Measure Unit)), stronglyMeasurable_const,
      stronglyMeasurable_const, by simp [f], by simp [f], ?_, ?_⟩
    · intro u v
      exact integrable_zero_measure
    · exact integrable_zero_measure
  · funext u v
    simp [f, rankOneKernel, packedLimitCut]
  · simp [f, rankOneMass]

open Classical in
theorem packedLimitRep_nonneg {m : ℕ} {b : Fin m → ℝ}
    {K : PackedLimitSite m → PackedLimitSite m → ℝ} {M : ℝ} (h : PackedLimitRep b K M) :
    0 ≤ M := by
  obtain ⟨Θ, s, f, _, _, hm⟩ := h
  let : MeasurableSpace Θ := s
  rw [← hm]
  exact rankOneMass_nonneg _ f

open Classical in
theorem packedLimitRep_factors {m : ℕ} (b : Fin m → ℝ) {Θ : Type} [MeasurableSpace Θ]
    (ν : Measure Θ) [SigmaFinite ν] (A B : Θ → PackedLimitSite m → ℝ)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (hAs : ∀ᵐ p ∂ν, Integrable (fun u => A p u ^ 2) (fredholmMeasure b))
    (hBs : ∀ᵐ p ∂ν, Integrable (fun v => B p v ^ 2) (fredholmMeasure b))
    (hev : ∀ u ∈ Fredholm.thresholdSet b, ∀ v ∈ Fredholm.thresholdSet b,
      Integrable (fun p => A p u * B p v) ν)
    (hm : Integrable (fun p => factorL2 (fredholmMeasure b) (A p) *
      factorL2 (fredholmMeasure b) (B p)) ν) :
    PackedLimitRep b (fun u v => ∫ p, A p u * B p v ∂ν)
      (∫ p, factorL2 (fredholmMeasure b) (A p) * factorL2 (fredholmMeasure b) (B p) ∂ν) := by
  let S := Fredholm.thresholdSet b
  have hS := Fredholm.measurableSet_thresholdSet b
  let f : RankOneFamily (PackedLimitSite m) Θ := ⟨ν, fun p => S.indicator (A p),
    fun p => S.indicator (B p)⟩
  have hcut (C : Θ → PackedLimitSite m → ℝ) (p : Θ) :
      (fun u => (S.indicator (C p) u) ^ 2) =ᵐ[fredholmMeasure b] (fun u => C p u ^ 2) :=
    (packedFactors_ae_threshold b).mono fun u hu => by
      change S.indicator (C p) u ^ 2 = C p u ^ 2
      rw [indicator_of_mem hu]
  have hleft : Measurable (Function.uncurry f.left) := by
    change Measurable (fun z : Θ × PackedLimitSite m => if z.2 ∈ S then A z.1 z.2 else 0)
    exact hA.ite (hS.preimage measurable_snd) measurable_const
  have hright : Measurable (Function.uncurry f.right) := by
    change Measurable (fun z : Θ × PackedLimitSite m => if z.2 ∈ S then B z.1 z.2 else 0)
    exact hB.ite (hS.preimage measurable_snd) measurable_const
  have he (u v : PackedLimitSite m) (p : Θ) :
      f.left p u * f.right p v = if u ∈ S ∧ v ∈ S then A p u * B p v else 0 := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [f, hu, hv]
  have hw (p : Θ) : rankOneWeight (fredholmMeasure b) f p =
      factorL2 (fredholmMeasure b) (A p) * factorL2 (fredholmMeasure b) (B p) := by
    unfold rankOneWeight factorL2
    rw [show (∫ u, f.left p u ^ 2 ∂fredholmMeasure b) =
      ∫ u, A p u ^ 2 ∂fredholmMeasure b from integral_congr_ae (hcut A p),
      show (∫ u, f.right p u ^ 2 ∂fredholmMeasure b) =
      ∫ u, B p u ^ 2 ∂fredholmMeasure b from integral_congr_ae (hcut B p)]
  refine ⟨Θ, inferInstance, f, ⟨inferInstance, hleft.stronglyMeasurable, hright.stronglyMeasurable,
    hAs.mono (fun p hp => hp.congr (hcut A p).symm), hBs.mono (fun p hp => hp.congr (hcut B
      p).symm),
    ?_, ?_⟩, ?_, ?_⟩
  · intro u v
    simp_rw [he u v]
    split
    · rename_i h
      exact hev u h.1 v h.2
    · exact integrable_zero _ _ _
  · change Integrable (rankOneWeight (fredholmMeasure b) f) ν
    exact hm.congr (Eventually.of_forall fun p => (hw p).symm)
  · funext u v
    simp_rw [rankOneKernel, he u v]
    unfold packedLimitCut
    split
    · rfl
    · exact integral_zero Θ ℝ
  · change (∫ p, rankOneWeight (fredholmMeasure b) f p ∂ν) = _
    simp only [hw]

open Classical in
theorem packedLimitRep_signed {m : ℕ} (b : Fin m → ℝ) {Θ : Type} [MeasurableSpace Θ]
    (ν : Measure Θ) [SigmaFinite ν] (A B : Θ → PackedLimitSite m → ℝ)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (hAs : ∀ᵐ p ∂ν, Integrable (fun u => A p u ^ 2) (fredholmMeasure b))
    (hBs : ∀ᵐ p ∂ν, Integrable (fun v => B p v ^ 2) (fredholmMeasure b))
    (hev : ∀ u ∈ Fredholm.thresholdSet b, ∀ v ∈ Fredholm.thresholdSet b,
      Integrable (fun p => A p u * B p v) ν)
    (hm : Integrable (fun p => factorL2 (fredholmMeasure b) (A p) *
      factorL2 (fredholmMeasure b) (B p)) ν) :
    PackedLimitRep b (fun u v => -(∫ p, A p u * B p v ∂ν))
      (∫ p, factorL2 (fredholmMeasure b) (A p) * factorL2 (fredholmMeasure b) (B p) ∂ν) := by
  have h := packedLimitRep_factors b ν (fun p u => -A p u) B hA.neg hB
    (by simpa only [neg_sq] using hAs) hBs
    (fun u hu v hv => by
      simp only [neg_mul]
      exact (hev u hu v hv).neg)
    (by simpa only [factorL2, neg_sq] using hm)
  apply packedLimitRep_congr (by simpa only [factorL2, neg_sq] using h)
  intro u _ v _
  simp only [neg_mul, integral_neg]

open Classical in
theorem packedLimit_hitMeasure_ae {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (H : ℝ → Ω → Option (ℝ × ℝ))
    (hH : ∀ {V : Type} [MeasurableSpace V] (G : HitPoint → V), Measurable G →
      ∀ b : V, Measurable (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => G (p.1, q))).getD b))
    {S : Set HitPoint} (hS : MeasurableSet S)
    (hs : ∀ z w q, H z w = some q → (z, q) ∈ S) :
    ∀ᵐ p ∂hitPointMeasure ν H, p ∈ S := by
  rw [ae_iff]
  let F : HitPoint → ℝ≥0∞ := Sᶜ.indicator (fun _ => 1)
  have he : (∫⁻ p, F p ∂hitPointMeasure ν H) = 0 := by
    rw [packedHitTail_lintegral_hitPoint ν H hH F (measurable_const.indicator hS.compl)]
    have hz (p : ℝ × Ω) : ((H p.1 p.2).map (fun q => F (p.1, q))).getD 0 = (0 : ℝ≥0∞) := by
      cases hq : H p.1 p.2 with
      | none => rfl
      | some q =>
        change F (p.1, q) = 0
        exact indicator_of_notMem (show (p.1, q) ∉ Sᶜ from fun h => h (hs _ _ _ hq))
          (fun _ => (1 : ℝ≥0∞))
    simp only [hz, lintegral_zero]
  change (hitPointMeasure ν H) Sᶜ = 0
  simpa only [F, lintegral_indicator hS.compl, lintegral_const, Measure.restrict_apply_univ,
    one_mul] using he

open Classical in
theorem packedLimit_hitMeasure_sigmaFinite {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (H : ℝ → Ω → Option (ℝ × ℝ))
    (hH : ∀ {V : Type} [MeasurableSpace V] (G : HitPoint → V), Measurable G →
      ∀ b : V, Measurable (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => G (p.1, q))).getD b)) :
    SigmaFinite (hitPointMeasure ν H) := by
  let A (n : ℕ) : Set HitPoint := Prod.fst ⁻¹' Icc (-(n : ℝ)) n
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_Icc.preimage measurable_fst
  refine ⟨⟨⟨A, fun _ => mem_univ _, ?_, ?_⟩⟩⟩
  · intro n
    let F : HitPoint → ℝ≥0∞ := (A n).indicator (fun _ => 1)
    have hF : Measurable F := measurable_const.indicator (hA n)
    have he (p : ℝ × Ω) :
        ((H p.1 p.2).map (fun q => F (p.1, q))).getD 0 ≤
          (Icc (-(n : ℝ)) n ×ˢ (univ : Set Ω)).indicator (fun _ => (1 : ℝ≥0∞)) p := by
      cases hq : H p.1 p.2 with
      | none =>
        change 0 ≤ _
        positivity
      | some q =>
        change (A n).indicator (fun _ => (1 : ℝ≥0∞)) (p.1, q) ≤ _
        by_cases hp : p.1 ∈ Icc (-(n : ℝ)) n
        · rw [indicator_of_mem (show (p.1, q) ∈ A n from hp),
            indicator_of_mem (show p ∈ Icc (-(n : ℝ)) n ×ˢ univ from ⟨hp, mem_univ _⟩)]
        · rw [indicator_of_notMem (show (p.1, q) ∉ A n from hp)]
          positivity
    have hle := lintegral_mono (μ := volume.prod ν) he
    rw [← packedHitTail_lintegral_hitPoint ν H hH F hF] at hle
    simp only [F, lintegral_indicator (hA n), lintegral_indicator (measurableSet_Icc.prod
      MeasurableSet.univ), lintegral_const, Measure.restrict_apply_univ, one_mul,
      Measure.prod_prod, measure_univ, mul_one] at hle
    exact hle.trans_lt (isCompact_Icc.measure_lt_top)
  · apply Set.eq_univ_of_forall
    intro p
    obtain ⟨n, hn⟩ := exists_nat_ge |p.1|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩

open Classical in
theorem packedLimit_hitCore_measurable (R : ℝ) : MeasurableSet (hitCore R) :=
  (measurableSet_lt continuous_fst.abs.measurable measurable_const).inter
    ((measurableSet_lt (continuous_fst.comp continuous_snd).abs.measurable measurable_const).inter
      (measurableSet_lt (continuous_snd.comp continuous_snd).abs.measurable measurable_const))

open Classical in
theorem packedLimit_core_radius {k : ℕ} (h : PackedWedge k) (R₀ : ℝ) :
    ∃ R : ℝ, R₀ ≤ R ∧ 0 < R ∧ continuumHitMeasure h (frontier (hitCore R)) = 0 := by
  let ν := continuumHitMeasure h
  let g := packedReflectionWedge h (h.time 0)
  let : SigmaFinite ν := packedLimit_hitMeasure_sigmaFinite (gridGaussian g.sites)
    (rootLeftFirstHit g) (measurable_rootLeftFirstHit_output g)
  let f : HitPoint → ℝ := fun p => max |p.1| (max |p.2.1| |p.2.2|)
  have hf : Continuous f := continuous_fst.abs.max
    ((continuous_fst.comp continuous_snd).abs.max (continuous_snd.comp continuous_snd).abs)
  have hc : {r | 0 < ν (f ⁻¹' {r})}.Countable :=
    Measure.countable_meas_level_set_pos hf.measurable
  obtain ⟨R, hgood, hR⟩ := (hc.dense_compl ℝ).exists_mem_open isOpen_Ioi
    (nonempty_Ioi (a := max R₀ 0))
  refine ⟨R, (le_max_left ..).trans hR.le, (le_max_right ..).trans_lt hR, ?_⟩
  have he : hitCore R = f ⁻¹' Iio R := by
    ext p
    simp only [hitCore, f, mem_ofPred_eq, mem_preimage, mem_Iio, max_lt_iff]
  rw [he]
  refine measure_mono_null (fun p hp => ?_) (nonpos_iff_eq_zero.mp (not_lt.mp hgood))
  simpa only [frontier_Iio] using hf.frontier_preimage_subset (Iio R) hp

open Classical in
theorem packedLimit_discreteHit_bounds {k m : ℕ} (h : PackedWedge k)
    (r : Positive) (ξ b : Fin m → ℝ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in positiveAtZero,
      (∀ᵐ p ∂packedHitMeasure h ε,
        Integrable (fun u => packedHittingFactor h ε r ξ b p u ^ 2) (fredholmMeasure b) ∧
        Integrable (fun u => packedFreeFactor h ε r ξ b p.1 u ^ 2) (fredholmMeasure b)) ∧
      ∀ p ∈ hitCore R, ∀ u ∈ Fredholm.thresholdSet b,
        ‖packedHittingFactor h ε r ξ b p u‖ ≤ C * packedConjugatingWeight ξ u ∧
        ‖packedFreeFactor h ε r ξ b p.1 u‖ ≤ C := by
  obtain ⟨B₀, hbar⟩ := packed_barrier_upper h
  let B := max B₀ R
  obtain ⟨a, ha, hf⟩ := packedAiryFactors_shifted_bounds h r ξ b B
  obtain ⟨K, hK, hf⟩ := hf a 1 le_rfl one_pos
  have ha0 : 0 ≤ a := by linarith
  let C := K * Real.exp (max (2 * a * |R|) (|R| / 2))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hbar, hf] with ε hbar hf
  let G := packedHittingFactor h ε r ξ b
  let F := packedFreeFactor h ε r ξ b
  let ν := geometricSteps (packedSites h ε).card
  let S : Set HitPoint := {p | (∃ d : ℕ, p.2.1 = ε.val * (d : ℝ)) ∧ p.2.2 ≤ B}
  have hS : MeasurableSet S := by
    change MeasurableSet ({p : HitPoint | ∃ d : ℕ, p.2.1 = ε.val * (d : ℝ)} ∩
      {p : HitPoint | p.2.2 ≤ B})
    have hb : MeasurableSet {p : HitPoint | p.2.2 ≤ B} :=
      measurableSet_le (measurable_snd.comp measurable_snd) measurable_const
    refine MeasurableSet.inter ?_ hb
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun d =>
      (measurableSet_singleton (ε.val * (d : ℝ))).preimage (measurable_fst.comp measurable_snd)
  have hc : ∀ᵐ p ∂packedHitMeasure h ε, p ∈ S := by
    apply packedLimit_hitMeasure_ae ν _ (measurable_packedFirstHit_output h ε) hS
    intro z w q hq
    obtain ⟨d, ht, _, hb⟩ := packedHitTail_success h ε z w hq
    exact ⟨⟨d.val, ht⟩, hb.le.trans ((hbar d).trans (le_max_left ..))⟩
  constructor
  · filter_upwards [hc] with p hp
    obtain ⟨⟨d, hd⟩, hB⟩ := hp
    obtain ⟨hF, hG, _⟩ := hf p.1 p.2.2 d hB
    refine ⟨?_, ?_⟩
    · have hL := (memLp_two_iff_integrable_sq
        (packedHittingFactor_measurable h ε r ξ b (p.1, ε.val * (d : ℝ),
          p.2.2)).aestronglyMeasurable).mp hG
      rwa [← hd] at hL
    · exact (memLp_two_iff_integrable_sq
        (packedFreeFactor_measurable h ε r ξ b p.1).aestronglyMeasurable).mp hF
  · intro p hp u hu
    obtain ⟨hz, _, hy⟩ := hp
    let d := ⌊p.2.1 / ε.val⌋.toNat
    have hG : G p = G (p.1, ε.val * (d : ℝ), p.2.2) := by
      funext v
      simp only [G, packedHittingFactor, packedFactors_hit_time_floor, d]
    obtain ⟨_, _, _, _, hF, hG'⟩ := hf p.1 p.2.2 d
      ((le_abs_self p.2.2).trans (hy.le.trans (le_max_right ..)))
    have hx : 0 ≤ u.2 - b u.1 := sub_nonneg.mpr (le_of_lt hu)
    have h₁ : a * min p.1 0 + 2 * a * max p.1 0 ≤ max (2 * a * |R|) (|R| / 2) := by
      have hh := max_le (le_abs_self p.1) (abs_nonneg p.1)
      have hR := hz.le.trans (le_abs_self R)
      have he := mul_le_mul_of_nonneg_left (hh.trans hR) (by positivity : 0 ≤ 2 * a)
      have hm := mul_nonpos_of_nonneg_of_nonpos ha0 (min_le_right p.1 0)
      exact (by linarith only [he, hm] : _ ≤ 2 * a * |R|).trans (le_max_left ..)
    have h₂ : (1 / 2 : ℝ) * p.2.2 - 1 ^ 2 * (ε.val * (d : ℝ)) ≤
        max (2 * a * |R|) (|R| / 2) := by
      have hh := (le_abs_self p.2.2).trans (hy.le.trans (le_abs_self R))
      have ht : 0 ≤ ε.val * (d : ℝ) := mul_nonneg ε.property.le (Nat.cast_nonneg _)
      exact (by linarith only [hh, ht] : _ ≤ |R| / 2).trans (le_max_right ..)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine ⟨?_, ?_⟩
    · rw [show packedHittingFactor h ε r ξ b p u = G (p.1, ε.val * (d : ℝ), p.2.2) u
        from congrFun hG u]
      apply (hG' u hu).trans
      apply mul_le_mul_of_nonneg_right _ (packedConjugatingWeight_pos ξ u).le
      apply (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) hK)
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hx
    · apply (hF u hu).trans
      apply (div_le_self (by positivity) (packedConjugatingWeight_one_le ξ u)).trans
      apply (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) hK)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha0) hx

open Classical in
theorem packedLimit_continuumHit_square {k m : ℕ} (h : PackedWedge k)
    (r : Positive) (ξ b : Fin m → ℝ) (p : HitPoint) :
    Integrable (fun u => continuumHittingFactor h r ξ p u ^ 2) (fredholmMeasure b) ∧
    Integrable (fun u => continuumFreeFactor h r ξ p.1 u ^ 2) (fredholmMeasure b) := by
  let R := max |p.1| (max |p.2.1| |p.2.2|)
  have hp₁ : |p.1| ≤ R := le_max_left ..
  have hp₂ : |p.2.1| ≤ R := (le_max_left ..).trans (le_max_right ..)
  have hp₃ : |p.2.2| ≤ R := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨C, hC, hb⟩ := packedFactors_continuum_bounds h r ξ b R 1 ((abs_nonneg _).trans hp₁)
    one_pos
  have hs {f : PackedLimitSite m → ℝ} (hf : Measurable f)
      (hbound : ∀ u ∈ Fredholm.thresholdSet b, |f u| ≤ C * packedFactorsEnvelope b 1 u) :
      Integrable (fun u => f u ^ 2) (fredholmMeasure b) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp
      (packedFactors_norm_of_bound b one_pos hC hf hbound).1
  exact ⟨hs (continuumHittingFactor_measurable _ _ _ _) (fun u hu => (hb p hp₁ hp₂ hp₃ u hu).2),
    hs (continuumFreeFactor_measurable _ _ _ _) (fun u hu => (hb p hp₁ hp₂ hp₃ u hu).1)⟩

end KPZDirectedLandscape.TASEP
