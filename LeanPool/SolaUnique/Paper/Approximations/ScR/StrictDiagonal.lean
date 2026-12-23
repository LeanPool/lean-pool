/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Approximations.ScR.PureData
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Library.Common.WeakGradient
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Classical.DualSeparation.SmoothLoads
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import LeanPool.SolaUnique.Library.Classical.DominatedSubsequence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Sc R: Strict Diagonal -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff CompactlySupported

namespace PLaplace.Paper

private theorem signed_integral_bound {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X)
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    σ.Integrable f ∧ ‖∫ᵛ x, f x ∂<•σ‖ ≤ B * (σ.totalVariation Set.univ).toReal := by
  have : IsFiniteMeasure σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hi : σ.Integrable f := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  refine ⟨hi, ?_⟩
  have hnorm : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  calc
    _ ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ * ∫ x, ‖f x‖ ∂σ.variation :=
      VectorMeasure.norm_integral_le_integral_norm
    _ ≤ ∫ x, ‖f x‖ ∂σ.variation := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (integral_nonneg fun _ =>
          norm_nonneg _)
    _ ≤ ∫ _ : X, B ∂σ.variation := integral_mono hi.norm (integrable_const _) hB
    _ = _ := by
      rw [integral_const, Measure.real, smul_eq_mul, mul_comm,
          SignedMeasure.totalVariation_eq_variation]

private theorem choose_diagonal {X : Type*} [MeasurableSpace X] {Test : Type*}
    (val : Test → X → ℝ) (hmeas : ∀ φ, Measurable (val φ))
    (hbounded : ∀ φ, ∃ B, ∀ x, ‖val φ x‖ ≤ B)
    (test : ℕ → Test)
    (hdense : ∀ (φ : Test) (ε : ℝ), 0 < ε → ∃ i, ∀ x, |val (test i) x - val φ x| ≤ ε)
    (m : ℕ → ℕ → SignedMeasure X) (lam : SignedMeasure X)
    (hmass : ∀ l, Tendsto (fun k => (m l k).totalVariation Set.univ)
      atTop (𝓝 (lam.totalVariation Set.univ)))
    (hconv : ∀ l φ, Tendsto (fun k => ∫ᵛ x, val φ x ∂<•(m l k)) atTop
      (𝓝 (∫ᵛ x, val φ x ∂<•lam)))
    (loadError valueError : ℕ → ℕ → ℝ)
    (hload : ∀ l, Tendsto (loadError l) atTop (𝓝 0))
    (hvalue : ∀ l, Tendsto (valueError l) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, (∀ l,
      |((m l (k l)).totalVariation Set.univ).toReal - (lam.totalVariation Set.univ).toReal| ≤
        1 / ((l : ℝ) + 1) ∧
      (∀ i ≤ l, |(∫ᵛ x, val (test i) x ∂<•(m l (k l))) -
          ∫ᵛ x, val (test i) x ∂<•lam| ≤ 1 / ((l : ℝ) + 1)) ∧
      loadError l (k l) ≤ 1 / ((l : ℝ) + 1) ∧ valueError l (k l) ≤ 1 / ((l : ℝ) + 1)) ∧
      Tendsto (fun l => (m l (k l)).totalVariation Set.univ) atTop (𝓝 (lam.totalVariation
          Set.univ)) ∧
      ∀ φ, Tendsto (fun l => ∫ᵛ x, val φ x ∂<•(m l (k l))) atTop (𝓝 (∫ᵛ x, val φ x ∂<•lam)) := by
  let δ := fun l : ℕ => 1 / ((l : ℝ) + 1)
  have hδ (l : ℕ) : 0 < δ l := by dsimp [δ]; positivity
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hreal (l : ℕ) : Tendsto (fun k => ((m l k).totalVariation Set.univ).toReal) atTop
      (𝓝 (lam.totalVariation Set.univ).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top lam.totalVariation _)).tendsto.comp (hmass l)
  have hchoose (l : ℕ) : ∃ k,
      |((m l k).totalVariation Set.univ).toReal - (lam.totalVariation Set.univ).toReal| ≤ δ l ∧
      (∀ i ≤ l, |(∫ᵛ x, val (test i) x ∂<•(m l k)) - ∫ᵛ x, val (test i) x ∂<•lam| ≤ δ l) ∧
      loadError l k ≤ δ l ∧ valueError l k ≤ δ l := by
    have hm := (Metric.tendsto_nhds.1 (hreal l) (δ l) (hδ l)).mono fun k hk =>
      (by simpa only [Real.dist_eq] using hk.le :
        |((m l k).totalVariation Set.univ).toReal - (lam.totalVariation Set.univ).toReal| ≤ δ l)
    have htests : ∀ᶠ k in atTop, ∀ i ≤ l,
        |(∫ᵛ x, val (test i) x ∂<•(m l k)) - ∫ᵛ x, val (test i) x ∂<•lam| ≤ δ l := by
      simp only [← Nat.lt_succ_iff, ← Finset.mem_range]
      refine (eventually_all_finset (Finset.range (l + 1))).2 fun i _ => ?_
      filter_upwards [Metric.tendsto_nhds.1 (hconv l (test i)) (δ l) (hδ l)] with k hk
      simpa only [Real.dist_eq] using hk.le
    exact (hm.and (htests.and (((hload l).eventually_le_const (hδ l)).and
      ((hvalue l).eventually_le_const (hδ l))))).exists
  choose k hk using hchoose
  have htvR : Tendsto (fun l => ((m l (k l)).totalVariation Set.univ).toReal) atTop
      (𝓝 (lam.totalVariation Set.univ).toReal) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun l => (hk l).1) hδt)
  refine ⟨k, hk, ?_, ?_⟩
  · have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htvR
    have hz := ENNReal.ofReal_toReal (measure_ne_top lam.totalVariation Set.univ)
    exact hz ▸ ht.congr (fun l => ENNReal.ofReal_toReal (measure_ne_top (m l (k
        l)).totalVariation _))
  · intro φ
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ htvR)
    obtain ⟨Cφ, hCφ⟩ := hbounded φ
    have htest (i : ℕ) :
        Tendsto (fun l => ∫ᵛ x, val (test i) x ∂<•(m l (k l))) atTop
          (𝓝 (∫ᵛ x, val (test i) x ∂<•lam)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδt
          (Eventually.of_forall fun _ => norm_nonneg _) ?_)
      exact (eventually_ge_atTop i).mono fun l hl => (hk l).2.1 i hl
    rw [Metric.tendsto_nhds]
    intro ε hε
    let B := max 0 M + (lam.totalVariation Set.univ).toReal + 1
    have hBp : 0 < B := by dsimp [B]; positivity
    obtain ⟨i, hi⟩ := hdense φ (ε / (3 * B)) (div_pos hε (by positivity))
    obtain ⟨Ci, hCi⟩ := hbounded (test i)
    have hsmall (σ : SignedMeasure X) (hσ : (σ.totalVariation Set.univ).toReal ≤ B) :
        dist (∫ᵛ x, val φ x ∂<•σ) (∫ᵛ x, val (test i) x ∂<•σ) ≤ ε / 3 := by
      have hI := (signed_integral_bound σ (hmeas φ) hCφ).1
      have hJ := (signed_integral_bound σ (hmeas (test i)) hCi).1
      rw [dist_eq_norm, ← VectorMeasure.integral_sub hI hJ]
      refine (signed_integral_bound σ ((hmeas φ).sub (hmeas (test i))) (B := ε / (3 * B))
          ?_).2.trans ?_
      · intro x
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
        exact hi x
      · calc
          _ ≤ ε / (3 * B) * B := mul_le_mul_of_nonneg_left hσ (by positivity)
          _ = ε / 3 := by field_simp
    have hlB : (lam.totalVariation Set.univ).toReal ≤ B := by
      dsimp [B]
      linarith [le_max_left 0 M]
    have hdB (l : ℕ) : ((m l (k l)).totalVariation Set.univ).toReal ≤ B := by
      have h := (Real.le_norm_self _).trans (hM _ ⟨l, rfl⟩)
      dsimp [B]
      linarith [le_max_right 0 M, ENNReal.toReal_nonneg (a := lam.totalVariation Set.univ)]
    filter_upwards [Metric.tendsto_nhds.1 (htest i) (ε / 3) (by positivity)] with l hl
    have hdist := dist_triangle4 (∫ᵛ x, val φ x ∂<•(m l (k l)))
      (∫ᵛ x, val (test i) x ∂<•(m l (k l))) (∫ᵛ x, val (test i) x ∂<•lam)
      (∫ᵛ x, val φ x ∂<•lam)
    have hlast := hsmall lam hlB
    rw [dist_comm] at hlast
    linarith [hsmall (m l (k l)) (hdB l)]

private theorem remainder_continuity {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (qField : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hqField : IsCaratheodory Ω qField)
    (M : (Fin n → ℝ) → ℝ)
    (hM : MemLp M (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hbound : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, len (qField x z) ≤ M x)
    (Ds : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (D : (Fin n → ℝ) → (Fin n → ℝ))
    (hDs : ∀ j, AEMeasurable (Ds j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hD : AEMeasurable D (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ht : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => Ds j x) atTop (𝓝 (D x)))
    (Rs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (R : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hRs : ∀ j (φ : P.testSubmodule Ω p), Rs j φ =
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (qField x (Ds j x)) (WithLp.ofLp ((φ : SobolevSpace Ω
          p).grad x)))
    (hR : ∀ φ : P.testSubmodule Ω p, R φ =
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (qField x (D x)) (WithLp.ofLp ((φ : SobolevSpace Ω
          p).grad x))) :
    Tendsto Rs atTop (𝓝 R) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let E := EuclideanSpace ℝ (Fin n)
  let r := p / (p - 1)
  let q := ENNReal.ofReal r
  have hp₁ : 1 < p := by linarith
  have hr : r.HolderConjugate p := (Real.HolderConjugate.conjExponent hp₁).symm
  have : ENNReal.HolderConjugate q (ENNReal.ofReal p) := hr.ennrealOfReal
  have hr₁ : 1 ≤ r := (le_div_iff₀ (sub_pos.mpr hp₁)).mpr (by linarith)
  have : Fact (1 ≤ r) := ⟨hr₁⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hr₁⟩
  let A (g : (Fin n → ℝ) → (Fin n → ℝ)) := fun x => WithLp.toLp 2 (qField x (g x))
  have hAm {g : (Fin n → ℝ) → (Fin n → ℝ)} (hg : AEMeasurable g μ) : MemLp (A g) q μ := by
    refine hM.of_le ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      (aestronglyMeasurable_caratheodory_comp hqField hg.aestronglyMeasurable)) ?_
    filter_upwards [hbound] with x hx
    rw [show ‖A g x‖ = len (qField x (g x)) from norm_toLp_eq_len _]
    exact (hx _).trans (Real.le_norm_self _)
  let f (g : (Fin n → ℝ) → (Fin n → ℝ)) (hg : AEMeasurable g μ) := (hAm hg).toLp (A g)
  have hco (g : (Fin n → ℝ) → (Fin n → ℝ)) (hg : AEMeasurable g μ) : f g hg =ᵐ[μ] A g :=
    (hAm hg).coeFn_toLp
  have hf : Tendsto (fun j => f (Ds j) (hDs j)) atTop (𝓝 (f D hD)) := by
    have hc := (ae_all_iff (μ := μ)).2 fun j => hco (Ds j) (hDs j)
    refine tendsto_Lp_of_dominated (r := r) _ _ (hM.toLp M) ?_ ?_
    · filter_upwards [hc, hco D hD, hM.coeFn_toLp, hbound] with x hxs hx hxm hxb
      simp only [hxs, hx, hxm, A, norm_toLp_eq_len]
      exact ⟨fun _ => hxb _, hxb _⟩
    · filter_upwards [hc, hco D hD, ht, hqField.2] with x hxs hx hxt hxc
      simp only [hxs, hx, A]
      exact ((PiLp.continuous_toLp 2 _).comp hxc).continuousAt.tendsto.comp hxt
  let G : ↥(P.testSubmodule Ω p) →L[ℝ] Lp E (ENNReal.ofReal p) μ :=
    ((ContinuousLinearMap.snd ℝ (Lp ℝ (ENNReal.ofReal p) μ) (Lp E (ENNReal.ofReal p) μ)).comp
      ((WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).toContinuousLinearMap.comp
        (sobolevSubmodule Ω p).subtypeL)).comp (P.testSubmodule Ω p).subtypeL
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let K (g : Lp E q μ) : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ :=
    (B.lpPairing μ q (ENNReal.ofReal p) g).comp G
  have hK : Continuous K := (B.lpPairing μ q (ENNReal.ofReal p)).continuous.clm_comp_const G
  have hact (g : (Fin n → ℝ) → (Fin n → ℝ)) (hg : AEMeasurable g μ)
      (φ : P.testSubmodule Ω p) :
      K (f g hg) φ = ∫ x, dot (qField x (g x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂μ
          := by
    change B.lpPairing μ q (ENNReal.ofReal p) (f g hg) (φ : SobolevSpace Ω p).grad = _
    rw [B.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hco g hg] with x hx
    rw [hx]
    change inner ℝ (WithLp.toLp 2 (qField x (g x))) ((φ : SobolevSpace Ω p).grad x) = _
    rw [PiLp.inner_apply, dot]
    exact Finset.sum_congr rfl fun i _ => Real.inner_apply _ _
  have hRe : K (f D hD) = R := ContinuousLinearMap.ext fun φ => (hact D hD φ).trans (hR φ).symm
  rw [← hRe]
  exact (hK.continuousAt.tendsto.comp hf).congr fun j =>
    ContinuousLinearMap.ext fun φ => (hact (Ds j) (hDs j) φ).trans (hRs j φ).symm

private theorem to_local_jet {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {s : ℝ} {hs : 1 ≤ s} {w : (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → (Fin n → ℝ)}
    (hw : MemSobolev Ω s hs w D) : MemSobolevLoc Ω s hs w D :=
  ⟨fun _ _ hV => hw.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    fun _ _ hV => hw.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
        hw.2.2⟩

private theorem truncation_limits {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (w : (Fin n → ℝ) → ℝ) (Dw : (Fin n → ℝ) → (Fin n → ℝ)) (hw : MemSobolev Ω 1 le_rfl w Dw)
    (T : ℕ → SobolevSpace Ω p)
    (hT : ∀ k : ℕ, (T k).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc ((k : ℝ) + 1) (by positivity) (w x)) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    (∀ᵐ x ∂μ, Tendsto (fun k => WithLp.ofLp ((T k).grad x)) atTop (𝓝 (Dw x))) ∧
    Tendsto (fun k : ℕ => ∫ x, |trunc ((k : ℝ) + 1) (by positivity) (w x) - w x| ∂μ) atTop (𝓝 0)
        := by
  dsimp only
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hkTop : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hD (k : ℕ) : (fun x => WithLp.ofLp ((T k).grad x)) =ᵐ[μ]
      fun x => if |w x| < (k : ℝ) + 1 then Dw x else 0 := by
    have hc := ((lem_chain Ω p hp hpn).2.1 w Dw (to_local_jet hw)).2 ((k : ℝ) + 1) (by positivity)
    have hTk := memSobolevLoc_of_sobolevSpace Fact.out (T k)
    have hc' : MemSobolevLoc Ω 1 le_rfl (T k).value (fun x => if |w x| < (k : ℝ) + 1 then Dw x
        else 0) :=
      ⟨fun V hVc hV => (hc.1 V hVc hV).ae_eq
          (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hV) (hT k).symm),
        hc.2.1, hasWeakGradient_congr_ae hc.2.2 (hT k).symm (EventuallyEq.refl _ _)⟩
    exact weakGradient_ae_eq_of_memLpLoc hTk hc'
  have hab (x : Fin n → ℝ) : ∀ᶠ k : ℕ in atTop, |w x| < (k : ℝ) + 1 := hkTop.eventually_gt_atTop _
  refine ⟨?_, ?_⟩
  · filter_upwards [(ae_all_iff (μ := μ)).2 hD] with x hx
    exact tendsto_const_nhds.congr' ((hab x).mono fun k hk => by simpa only [ite_eq_left hk]
        using (hx k).symm)
  · have hwi := memLp_one_iff_integrable.mp (by simpa only [ENNReal.ofReal_one] using hw.1)
    let err := fun (k : ℕ) x => |trunc ((k : ℝ) + 1) (by positivity) (w x) - w x|
    have hlim : Tendsto (fun k => ∫ x, err k x ∂μ) atTop (𝓝 (∫ _ : Fin n → ℝ, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 2 * |w x|) (fun k => ?_)
        (hwi.abs.const_mul 2) (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · exact continuous_abs.comp_aestronglyMeasurable
          (((continuous_trunc ((k : ℝ) + 1) (by positivity)).comp_aestronglyMeasurable
            hwi.aestronglyMeasurable).sub hwi.aestronglyMeasurable)
      · change ‖|trunc ((k : ℝ) + 1) (by positivity) (w x) - w x|‖ ≤ 2 * |w x|
        rw [Real.norm_eq_abs, abs_abs, two_mul]
        exact (abs_sub _ _).trans (add_le_add_left (abs_trunc_le _ _ _) _)
      · apply tendsto_const_nhds.congr'
        filter_upwards [hab x] with k hk
        have h := abs_lt.mp hk
        simp only [err, trunc, min_eq_left h.2.le, max_eq_right h.1.le, sub_self, abs_zero]
    simpa only [integral_zero] using hlim

private theorem sub_smooth_pairing {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (lam : SignedMeasure ↥(P.carrier Ω)) (L F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hL : IsEnergyPairing P Ω hΩb hΩL p lam L)
    (f : (Fin n → ℝ) → ℝ) (hf : Problem.dirichlet.IsSmoothTest Ω f)
    (hF : ∀ φ : P.testSubmodule Ω p,
      F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x) :
    IsEnergyPairing P Ω hΩb hΩL p
      (lam - (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f x)) (L - F) := by
  intro φ hφ
  obtain ⟨w, hw, hlamI, hLw⟩ := hL φ hφ
  let X := ↥(P.carrier Ω)
  let μ := volume.comap (Subtype.val : X → (Fin n → ℝ))
  let d : X → ℝ := fun x => f x
  let g : X → ℝ := fun x => φ x
  have hC : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  have hsub : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
    cases P with
    | dirichlet => exact subset_closure
    | neumann => exact le_rfl
  have hsub' : (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
    cases P with
    | dirichlet => exact le_rfl
    | neumann => exact subset_closure
  have hi : Integrable d μ := (integrableOn_iff_comap_subtypeVal hC).1
    (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1).integrableOn
  have hφc : Continuous φ := by
    cases P
    · exact hφ.1.continuous
    · exact (show ContDiff ℝ ∞ φ from hφ).continuous
  obtain ⟨C, hCφ⟩ := hΩb.isCompact_closure.bddAbove_image hφc.norm.continuousOn
  have hg : Measurable g := hφc.measurable.comp measurable_subtype_coe
  have hgC (x : X) : ‖g x‖ ≤ C := hCφ ⟨x, hsub x.property, rfl⟩
  have hp := isFiniteMeasure_withDensity_ofReal hi.2
  have hm := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hp' : (μ.withDensity (fun x => ENNReal.ofReal (d x))).toSignedMeasure.Integrable g := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hgC)
  have hm' : (μ.withDensity (fun x => ENNReal.ofReal (-d x))).toSignedMeasure.Integrable g := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hgC)
  have hdi : (μ.withDensityᵥ d).Integrable g := by
    rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hi]
    exact hp'.sub_vectorMeasure hm'
  have hde : ∫ᵛ x, g x ∂<•(μ.withDensityᵥ d) = ∫ x, d x * g x ∂μ := by
    rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hi,
      VectorMeasure.integral_sub_vectorMeasure hp' hm', VectorMeasure.integral_toSignedMeasure,
      VectorMeasure.integral_toSignedMeasure,
      integral_withDensity_eq_integral_toReal_smul₀
          hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀
        (f := fun x => ENNReal.ofReal (-d x))
            hi.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hiPos := hi.pos_part.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hgC)
    have hiNeg : Integrable (fun x => max (-d x) 0 * g x) μ := hi.neg_part.mul_bdd
        hg.aestronglyMeasurable (ae_of_all _ hgC)
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
    rw [← integral_sub hiPos hiNeg]
    congr 1
    funext x
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hfw : F w = ∫ x, d x * g x ∂μ := by
    rw [hF, integral_subtype_comap hC (fun x => f x * φ x)]
    have hzero (x : Fin n → ℝ) (hx : x ∉ (Ω : Set (Fin n → ℝ))) : f x * φ x = 0 := by
      have hfzero : f x = 0 := Function.notMem_support.mp fun hx' =>
        hx (hf.2.2 (subset_tsupport _ hx'))
      rw [hfzero, zero_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hzero x (fun hxΩ => hx
        (hsub' hxΩ))),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact integral_congr_ae (hw.mono fun x hx => congrArg (f x * ·) hx)
  refine ⟨w, hw, hlamI.sub_vectorMeasure hdi, ?_⟩
  rw [sub_apply, VectorMeasure.integral_sub_vectorMeasure hlamI hdi, hLw, hfw, hde]

private theorem apply_le_operator_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) (v : V) : ‖L v‖ ≤ ‖L‖ * ‖v‖ :=
  L.le_opNorm v

private theorem energy_measure_of_pairing {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (m : SignedMeasure ↥(P.carrier Ω)) (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hL : IsEnergyPairing P Ω hΩb hΩL p m L) :
    IsEnergyMeasure P Ω hΩb p m := by
  let V := ↥(P.testSubmodule Ω p)
  let iV : NormedAddCommGroup V := Submodule.normedAddCommGroup (P.testSubmodule Ω p)
  let iS : NormedSpace ℝ V := Submodule.normedSpace (P.testSubmodule Ω p)
  refine ⟨‖L‖, fun φ hφ => ?_⟩
  obtain ⟨w, hw, hi, he⟩ := hL φ hφ
  refine ⟨w, hw, hi, ?_⟩
  rw [← he, ← Real.norm_eq_abs]
  exact @apply_le_operator_norm V iV iS L w

private theorem load_cancellation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L F R : X →L[ℝ] ℝ) (φ : X) : L φ + R φ = (L - F) φ + (F + R) φ := by
  rw [sub_apply, add_apply]
  ring

private theorem dot_flux_sum {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {A B C Ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    (he : ∀ᵐ x ∂μ, A x = B x + C x)
    (hB : Integrable (fun x => dot (B x) (Ψ x)) μ)
    (hC : Integrable (fun x => dot (C x) (Ψ x)) μ) :
    Integrable (fun x => dot (A x) (Ψ x)) μ ∧
    ∫ x, dot (A x) (Ψ x) ∂μ = (∫ x, dot (B x) (Ψ x) ∂μ) + ∫ x, dot (C x) (Ψ x) ∂μ := by
  have he' : (fun x => dot (A x) (Ψ x)) =ᵐ[μ] fun x => dot (B x) (Ψ x) + dot (C x) (Ψ x) := by
    filter_upwards [he] with x hx
    simp only [hx, dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact ⟨(hB.add hC).congr he'.symm, (integral_congr_ae he').trans (integral_add hB hC)⟩

private theorem return_to_original_field {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (a b Q : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (T Z : SobolevSpace Ω p)
    (hflux : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      a x (WithLp.ofLp (Z.grad x)) = b x (WithLp.ofLp (T.grad x)) + Q x (WithLp.ofLp (T.grad x)))
    (m : SignedMeasure ↥(P.carrier Ω)) (hT : SatisfiesEnergyEquation P Ω hΩb hΩL p b m 0 T)
    (f : (Fin n → ℝ) → ℝ) (hf : Problem.dirichlet.IsSmoothTest Ω f)
    (F R : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hF : ∀ φ : P.testSubmodule Ω p,
      F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x)
    (hR : ∀ φ : P.testSubmodule Ω p,
      Integrable (fun x => dot (Q x (WithLp.ofLp (T.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω
          p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      R φ = ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Q x (WithLp.ofLp (T.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) :
    let m' := m - (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ (fun
        x => f x)
    IsEnergyMeasure P Ω hΩb p m' ∧ SatisfiesEnergyEquation P Ω hΩb hΩL p a m' (F + R) Z := by
  intro m'
  obtain ⟨L, hL, hEq⟩ := hT
  have hm' := sub_smooth_pairing P Ω hΩb hΩL p m L F hL f hf hF
  refine ⟨energy_measure_of_pairing P Ω hΩb hΩL p _ (L - F) hm', L - F, hm', fun φ => ?_⟩
  have hi := dot_flux_sum (Ψ := fun x => WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))
    hflux (hEq φ).1 (hR φ).1
  refine ⟨hi.1, hi.2.trans ?_⟩
  calc
    _ = L φ + R φ := by rw [(hEq φ).2, zero_apply, add_zero, (hR φ).2]
    _ = _ := @load_cancellation ↥(P.testSubmodule Ω p)
      (Submodule.normedAddCommGroup (P.testSubmodule Ω p)) (Submodule.normedSpace
          (P.testSubmodule Ω p))
      L F R φ

private theorem centered_value {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (T : SobolevSpace Ω p) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let c := (volume.real (Ω : Set (Fin n → ℝ)))⁻¹ * ∫ x, T.value x ∂μ
    let Z := T - c • oneSobolev Ω hΩb p
    Z.grad = T.grad ∧ ∫ x, Z.value x ∂μ = 0 := by
  dsimp only
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let c := (volume.real (Ω : Set (Fin n → ℝ)))⁻¹ * ∫ x, T.value x ∂μ
  let Z := T - c • oneSobolev Ω hΩb p
  have hpos : 0 < volume.real (Ω : Set (Fin n → ℝ)) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩc.nonempty).ne' hΩb.measure_lt_top.ne
  refine ⟨?_, ?_⟩
  · change T.grad - c • (oneSobolev Ω hΩb p).grad = T.grad
    rw [show (oneSobolev Ω hΩb p).grad = 0 from rfl, smul_zero, sub_zero]
  · have hone : ⇑(oneSobolev Ω hΩb p).value =ᵐ[μ] fun _ => (1 : ℝ) :=
      (memLp_const (1 : ℝ)).coeFn_toLp
    have hz : ⇑Z.value =ᵐ[μ] fun x => T.value x - c := by
      have hZv : Z.value = T.value - c • (oneSobolev Ω hΩb p).value := rfl
      filter_upwards [Lp.coeFn_sub T.value (c • (oneSobolev Ω hΩb p).value),
        Lp.coeFn_smul c (oneSobolev Ω hΩb p).value, hone] with x hx hs h1
      rw [hZv, hx, Pi.sub_apply, hs, Pi.smul_apply, h1, smul_eq_mul, mul_one]
    rw [integral_congr_ae hz, integral_sub ((Lp.memLp T.value).integrable
        (ENNReal.one_le_ofReal.mpr (Fact.out : 1 ≤ p))) (integrable_const c), setIntegral_const,
      smul_eq_mul]
    change (∫ x, T.value x ∂μ) - volume.real (Ω : Set (Fin n → ℝ)) *
      ((volume.real (Ω : Set (Fin n → ℝ)))⁻¹ * ∫ x, T.value x ∂μ) = 0
    rw [mul_inv_cancel_left₀ hpos.ne', sub_self]

private theorem remainder_limit_from_gradient_difference {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (Q : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hQ : IsCaratheodory Ω Q)
    (M : (Fin n → ℝ) → ℝ)
    (hM : MemLp M (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hbound : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, len (Q x z) ≤ M x)
    (Dw : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (Dv : (Fin n → ℝ) → (Fin n → ℝ))
    (hwm : ∀ l, AEMeasurable (Dw l) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hvm : AEMeasurable Dv (volume.restrict (Ω : Set (Fin n → ℝ))))
    (d : ℕ → SobolevSpace Ω p) (hdt : Tendsto d atTop (𝓝 0))
    (hd : ∀ l, (fun x => WithLp.ofLp ((d l).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => Dw l x - Dv x)
    (Rs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (R : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hRs : ∀ l (φ : P.testSubmodule Ω p), Rs l φ =
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (Q x (Dw l x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad
          x)))
    (hR : ∀ φ : P.testSubmodule Ω p, R φ =
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (Q x (Dv x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad
          x))) :
    Tendsto Rs atTop (𝓝 R) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hdt' : Tendsto (fun j => (d j).grad) atTop (𝓝 0) :=
    continuous_sobolev_grad.continuousAt.tendsto.comp hdt
  refine Filter.tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨τ, _, _, hτ, _⟩ := exists_dominated_subsubsequence
    (fun j => (d (σ j)).grad) 0 (hdt'.comp hσ) id strictMono_id
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun j => Dw (σ (τ j)) x) atTop (𝓝 (Dv x)) := by
    filter_upwards [hτ, (ae_all_iff (μ := μ)).2 hd, Lp.coeFn_zero (EuclideanSpace ℝ (Fin n))
        (ENNReal.ofReal p) μ]
      with x hx hxe hzero
    have hh := (PiLp.continuous_ofLp 2 _).continuousAt.tendsto.comp hx.2.2.2
    have hh' : Tendsto (fun j => Dw (σ (τ j)) x - Dv x) atTop (𝓝 0) := by
      have hzero' : (0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ) x = 0 := hzero
      have hh₀ : Tendsto (fun j => WithLp.ofLp ((d (σ (τ j))).grad x)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, hzero', WithLp.ofLp_zero] using hh
      exact hh₀.congr fun j => hxe (σ (τ j))
    simpa only [sub_add_cancel, zero_add] using hh'.add_const (Dv x)
  exact ⟨τ, remainder_continuity P Ω p hp Q hQ M hM hbound (fun j => Dw (σ (τ j))) Dv
    (fun j => hwm _) hvm hpt (fun j => Rs (σ (τ j))) R (fun j => hRs _) hR⟩

private theorem density_mass_neumann {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (hf : Problem.dirichlet.IsSmoothTest Ω f) :
    ((volume.comap (Subtype.val : ↥(Problem.neumann.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
      (fun x => f x)) Set.univ = ∫ x in (Ω : Set (Fin n → ℝ)), f x := by
  have hC : MeasurableSet (Problem.neumann.carrier Ω) := isClosed_closure.measurableSet
  have hi : Integrable (fun x : ↥(Problem.neumann.carrier Ω) => f x)
      (volume.comap Subtype.val) := (integrableOn_iff_comap_subtypeVal (μ := volume) hC).1
    (hf.1.continuous.integrable_of_hasCompactSupport (μ := volume) hf.2.1).integrableOn
  have hzero (x : Fin n → ℝ) (hx : x ∉ (Ω : Set (Fin n → ℝ))) : f x = 0 :=
    Function.notMem_support.mp fun hin => hx (hf.2.2 (subset_tsupport _ hin))
  rw [withDensityᵥ_apply hi MeasurableSet.univ, setIntegral_univ, integral_subtype_comap hC,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Problem.neumann.carrier Ω)
      (fun x hx => hzero x (fun h => hx (subset_closure h))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]

private theorem balance_of_reassembled_load {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (m : SignedMeasure ↥(Problem.neumann.carrier Ω)) (hm : m Set.univ = 0)
    (f : (Fin n → ℝ) → ℝ) (hf : Problem.dirichlet.IsSmoothTest Ω f) (A : (Fin n → ℝ) → (Fin n → ℝ))
    (F R : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hF : ∀ φ : Problem.neumann.testSubmodule Ω p,
      F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x)
    (hR : ∀ φ : Problem.neumann.testSubmodule Ω p,
      R φ = ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) :
    IsNeumannBalanced Ω hΩb p
      (m - (volume.comap (Subtype.val : ↥(Problem.neumann.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f x)) (F + R) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let one : ↥(Problem.neumann.testSubmodule Ω p) := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
  have h1 : ⇑(one : SobolevSpace Ω p).value =ᵐ[μ] fun _ => (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hf1 : F one = ∫ x, f x ∂μ := by
    rw [hF]
    apply integral_congr_ae
    filter_upwards [h1] with x hx
    rw [hx, mul_one]
  have hr1 : R one = 0 := by
    rw [hR]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    have h1g : (one : SobolevSpace Ω p).grad = 0 := rfl
    simp only [h1g]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ] with x hx
    change dot (A x) (WithLp.ofLp ((0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ) x)) = 0
    rw [hx, Pi.zero_apply, WithLp.ofLp_zero, dot_zero]
  change ((m - _ : SignedMeasure _) Set.univ) + (F + R) one = 0
  rw [sub_apply, density_mass_neumann Ω f hf, hm, add_apply, hf1, hr1, add_zero, zero_sub,
      neg_add_cancel]

private theorem choose_strict_heights {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (lam : SignedMeasure ↥(P.carrier Ω)) (measures : ℕ → ℕ → SignedMeasure ↥(P.carrier Ω))
    (tests : ℕ → ↥(P.carrier Ω) → ℝ) :
    let admissible (φ : ↥(P.carrier Ω) → ℝ) := Continuous φ ∧ (P = .dirichlet → HasCompactSupport φ)
    (∀ i, admissible (tests i)) →
    (∀ φ, admissible φ → ∀ ε > 0, ∃ i, ∀ x, |tests i x - φ x| ≤ ε) →
    (∀ l, IsStrictlyConvergent P Ω hΩb (measures l) lam) →
    ∀ (rerr verr : ℕ → ℕ → ℝ),
      (∀ l, Tendsto (rerr l) atTop (𝓝 0)) → (∀ l, Tendsto (verr l) atTop (𝓝 0)) →
    ∃ k : ℕ → ℕ,
      (∀ l, |((measures l (k l)).totalVariation Set.univ).toReal - (lam.totalVariation
          Set.univ).toReal| ≤
          1 / ((l : ℝ) + 1) ∧
        (∀ i ≤ l, |(∫ᵛ x, tests i x ∂<•(measures l (k l))) - ∫ᵛ x, tests i x ∂<•lam| ≤ 1 / ((l :
            ℝ) + 1)) ∧
        rerr l (k l) ≤ 1 / ((l : ℝ) + 1) ∧ verr l (k l) ≤ 1 / ((l : ℝ) + 1)) ∧
      IsStrictlyConvergent P Ω hΩb (fun l => measures l (k l)) lam := by
  intro admissible htests hdense hm rerr verr hrerr hverr
  let Test := {φ // admissible φ}
  let test : ℕ → Test := fun i => ⟨tests i, htests i⟩
  have hb (φ : Test) : ∃ B, ∀ x, ‖φ.1 x‖ ≤ B := by
    rcases φ with ⟨φ, hφ⟩
    cases P with
    | dirichlet => exact hφ.1.bounded_above_of_compact_support (hφ.2 rfl)
    | neumann =>
      have : CompactSpace ↥(Problem.neumann.carrier Ω) :=
        isCompact_iff_compactSpace.mp hΩb.isCompact_closure
      obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hφ.1.norm.continuousOn
      exact ⟨C, fun x => hC ⟨x, Set.mem_univ _, rfl⟩⟩
  have hmconv (l : ℕ) (φ : Test) :
      Tendsto (fun k => ∫ᵛ x, φ.1 x ∂<•(measures l k)) atTop (𝓝 (∫ᵛ x, φ.1 x ∂<•lam)) := by
    cases P with
    | dirichlet => exact (hm l).1 (⟨⟨φ.1, φ.2.1⟩, φ.2.2 rfl⟩ : C_c(↥(Problem.dirichlet.carrier
        Ω), ℝ))
    | neumann => exact (hm l).1 (⟨φ.1, φ.2.1⟩ : C(↥(Problem.neumann.carrier Ω), ℝ))
  have hmtv (l : ℕ) : Tendsto (fun k => (measures l k).totalVariation Set.univ) atTop
      (𝓝 (lam.totalVariation Set.univ)) := by cases P <;> exact (hm l).2
  obtain ⟨k, hk, hdiagTV, hdiagTest⟩ :=
    choose_diagonal (fun φ : Test => φ.1) (fun φ => φ.2.1.measurable) hb test
      (fun φ ε hε => hdense φ.1 φ.2 ε hε) measures lam hmtv hmconv rerr verr hrerr hverr
  have hstrict : IsStrictlyConvergent P Ω hΩb (fun l => measures l (k l)) lam := by
    cases P with
    | dirichlet => exact ⟨fun φ => hdiagTest ⟨φ, φ.continuous, fun _ => φ.hasCompactSupport⟩,
        hdiagTV⟩
    | neumann => exact ⟨fun φ => hdiagTest ⟨φ, φ.continuous, fun h => Problem.noConfusion h⟩,
        hdiagTV⟩
  exact ⟨k, hk, hstrict⟩

/-- `eq:sc-R#strict-diagonal`. The original-field
approximation formed from Sobolev truncations adds the fixed lift in Dirichlet and subtracts
each truncation's mean in Neumann. -/
@[expose] def IsReassembledStrictApproximation {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (lam : SignedMeasure ↥(P.carrier Ω)) (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (G : SobolevSpace Ω p) (T : ℕ → SobolevSpace Ω p)
    (measures : ℕ → SignedMeasure ↥(P.carrier Ω))
    (loads : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) : Prop :=
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let Z := fun l => match P with
    | .dirichlet => G + T l
    | .neumann => T l - ((volume.real (Ω : Set (Fin n → ℝ)))⁻¹ * ∫ x, (T l).value x ∂μ) •
      oneSobolev Ω hΩb p
  match P, lam, measures, ℒ, loads with
  | .dirichlet, lam, measures, ℒ, loads =>
    ∀ g : TraceSpace Ω hΩb hΩL p, Submodule.Quotient.mk G = g →
      IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a lam ℒ g measures loads (fun _ => g) Z
  | .neumann, lam, measures, ℒ, loads =>
    IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a lam ℒ measures loads Z

private theorem diagonal_load_convergence {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F Rt Rw : ℕ → V →L[ℝ] ℝ) (L R : V →L[ℝ] ℝ)
    (hF : Tendsto F atTop (𝓝 L)) (hRw : Tendsto Rw atTop (𝓝 R))
    (hclose : ∀ l, ‖Rt l - Rw l‖ ≤ 1 / ((l : ℝ) + 1)) :
    Tendsto (fun l => F l + Rt l) atTop (𝓝 (L + R)) := by
  have hn : Tendsto (fun l => ‖Rt l - Rw l‖) atTop (𝓝 0) :=
    squeeze_zero (fun l => norm_nonneg (Rt l - Rw l)) hclose tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun l => Rt l - Rw l) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero (f := fun l => Rt l - Rw l) (b := 0)).2
      (by simpa only [sub_zero] using hn)
  have hRt : Tendsto Rt atTop (𝓝 R) := by
    simpa only [sub_add_cancel, zero_add] using ht.add hRw
  exact hF.add hRt

private theorem reassembled_sequence {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)]
    (a b Q : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (G : SobolevSpace Ω p) (hG₀ : P = .neumann → G = 0)
    (hsplit : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z,
      a x (WithLp.ofLp (G.grad x) + z) = b x z + Q x z)
    (lam : SignedMeasure ↥(P.carrier Ω)) (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (m : ℕ → SignedMeasure ↥(P.carrier Ω))
    (f : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (T : ℕ → SobolevSpace Ω p) (Rt : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hf : ∀ l, Problem.dirichlet.IsSmoothTest Ω (f l)) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let measures := fun l => m l -
      (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ (fun x => f l x)
    (∀ l (φ : P.testSubmodule Ω p), F l φ = ∫ x, f l x * (φ : SobolevSpace Ω p).value x ∂μ) →
    (∀ l, T l ∈ P.testSubmodule Ω p ∧ SatisfiesEnergyEquation P Ω hΩb hΩL p b (m l) 0 (T l) ∧
      (P = .neumann → m l Set.univ = 0)) →
    (∀ l (φ : P.testSubmodule Ω p),
      Integrable (fun x => dot (Q x (WithLp.ofLp ((T l).grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) μ ∧
      Rt l φ = ∫ x, dot (Q x (WithLp.ofLp ((T l).grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω
          p).grad x)) ∂μ) →
    IsStrictlyConvergent P Ω hΩb measures lam → Tendsto (fun l => F l + Rt l) atTop (𝓝 ℒ) →
    IsReassembledStrictApproximation P Ω hΩb hΩL p a lam ℒ G T measures (fun l => F l + Rt l) := by
  intro μ measures hF hT hRt hstrict hℒdiag
  unfold IsReassembledStrictApproximation
  intro _ Z
  cases P with
  | dirichlet =>
    intro g hg
    have hZ (l : ℕ) :
        IsEnergyMeasure .dirichlet Ω hΩb p (measures l) ∧
        IsEnergyDirichletSolution Ω hΩb hΩL p a (measures l) (F l + Rt l) g
          (G + T l) := by
      have hflux : ∀ᵐ x ∂μ,
          a x (WithLp.ofLp ((G + T l).grad x)) =
            b x (WithLp.ofLp ((T l).grad x)) + Q x (WithLp.ofLp ((T l).grad x)) := by
        have hg' : (G + T l).grad = G.grad + (T l).grad := rfl
        filter_upwards [hsplit, Lp.coeFn_add G.grad (T l).grad] with x hx he
        rw [hg', he, Pi.add_apply, WithLp.ofLp_add]
        exact hx _
      obtain ⟨hE, hEq⟩ := return_to_original_field .dirichlet Ω hΩb hΩL p a b Q
        (T l) (G + T l) hflux (m l) (hT l).2.1
        (f l) (hf l) (F l) (Rt l) (hF l) (hRt l)
      refine ⟨hE, hEq, ?_⟩
      have ht0 : (Submodule.Quotient.mk (T l) : TraceSpace Ω hΩb hΩL p) = 0 :=
        (Submodule.Quotient.mk_eq_zero (zeroTraceSubspace Ω p)).mpr (hT l).1
      rw [Submodule.Quotient.mk_add, hg, ht0, add_zero]
    exact ⟨fun l => (hZ l).1, fun l => (hZ l).2, hstrict, hℒdiag, tendsto_const_nhds⟩
  | neumann =>
    have hZn (l : ℕ) := centered_value Ω hΩb hΩc p (T l)
    have hZ (l : ℕ) :
        IsEnergyMeasure .neumann Ω hΩb p (measures l) ∧
        SatisfiesEnergyEquation .neumann Ω hΩb hΩL p a (measures l) (F l + Rt l) (Z l) := by
      have hflux : ∀ᵐ x ∂μ,
          a x (WithLp.ofLp ((Z l).grad x)) =
            b x (WithLp.ofLp ((T l).grad x)) + Q x (WithLp.ofLp ((T l).grad x)) := by
        have hg : G.grad = 0 := by rw [hG₀ rfl]; rfl
        filter_upwards [hsplit, Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ]
            with x hx hzero
        have h := hx (WithLp.ofLp ((T l).grad x))
        rw [hg] at h
        rw [hZn l |>.1]
        simpa only [hzero, Pi.zero_apply, WithLp.ofLp_zero, zero_add] using h
      exact return_to_original_field .neumann Ω hΩb hΩL p a b Q
        (T l) (Z l) hflux (m l) (hT l).2.1
        (f l) (hf l) (F l) (Rt l) (hF l) (hRt l)
    refine ⟨fun l => (hZ l).1, fun l => (hZ l).2, hstrict, hℒdiag, ?_, fun l => (hZn l).2⟩
    exact fun l => balance_of_reassembled_load Ω hΩb p (m l) ((hT l).2.2 rfl)
      (f l) (hf l) (fun x => Q x (WithLp.ofLp ((T l).grad x)))
      (F l) (Rt l) (hF l) (fun φ => (hRt l φ).2)

/-- `eq:sc-R#strict-diagonal`. Choose positive integer heights
satisfying the four diagonal estimates and reconstruct a strict approximation for the original
field. The manuscript's positive indices and heights are represented by successors. -/
theorem eq_sc_R.strict_diagonal {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a b Q : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hQ : IsCaratheodory Ω Q)
    (G : SobolevSpace Ω p) (hG₀ : P = .neumann → G = 0)
    (H : (Fin n → ℝ) → ℝ) (C_P : ℝ)
    (lam : SignedMeasure ↥(P.carrier Ω)) (ℒ ℒc : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (m : ℕ → ℝ → SignedMeasure ↥(P.carrier Ω))
    (f : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (w : ℕ → (Fin n → ℝ) → ℝ) (Dw : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (v : (Fin n → ℝ) → ℝ) (Dv : (Fin n → ℝ) → (Fin n → ℝ))
    (d : ℕ → SobolevSpace Ω p) (T : ℕ → ℕ → SobolevSpace Ω p)
    (R : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (Rw : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (Rt : ℕ → ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (tests : ℕ → ↥(P.carrier Ω) → ℝ) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let M := fun x => C_P * H x ^ (p - 1)
    let fdx (l : ℕ) :=
      (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ (fun x => f l x)
    let admissible (φ : ↥(P.carrier Ω) → ℝ) := Continuous φ ∧ (P = .dirichlet → HasCompactSupport φ)
    (∀ i, admissible (tests i)) →
    (∀ φ, admissible φ → ∀ ε > 0, ∃ i, ∀ x, |tests i x - φ x| ≤ ε) →
    MemLp M (ENNReal.ofReal (p / (p - 1))) μ →
    (∀ᵐ x ∂μ, ∀ z, a x (WithLp.ofLp (G.grad x) + z) = b x z + Q x z ∧ len (Q x z) ≤ M x) →
    (∀ l, Problem.dirichlet.IsSmoothTest Ω (f l)) →
    (∀ l (φ : P.testSubmodule Ω p), F l φ = ∫ x, f l x * (φ : SobolevSpace Ω p).value x ∂μ) →
    Tendsto F atTop (𝓝 ℒc) → ℒ = ℒc + R →
    (∀ l, MemSobolev Ω 1 le_rfl (w l) (Dw l)) → MemSobolev Ω 1 le_rfl v Dv →
    (∀ l, (d l).value =ᵐ[μ] fun x => w l x - v x) →
    Tendsto d atTop (𝓝 0) →
    (∀ l k, (T l k).value =ᵐ[μ] fun x => trunc ((k : ℝ) + 1) (by positivity) (w l x)) →
    (∀ l k : ℕ, T l k ∈ P.testSubmodule Ω p ∧
      SatisfiesEnergyEquation P Ω hΩb hΩL p b (m l ((k : ℝ) + 1)) 0 (T l k) ∧
      (P = .neumann → m l ((k : ℝ) + 1) Set.univ = 0)) →
    (∀ l (ks : ℕ → ℝ), (∀ j, 0 < ks j) → Tendsto ks atTop atTop →
      IsStrictlyConvergent P Ω hΩb (fun j => m l (ks j) - fdx l) lam) →
    (∀ φ : P.testSubmodule Ω p,
      R φ = ∫ x, dot (Q x (Dv x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂μ) →
    (∀ l (φ : P.testSubmodule Ω p),
      Rw l φ = ∫ x, dot (Q x (Dw l x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂μ) →
    (∀ l k (φ : P.testSubmodule Ω p),
      Integrable (fun x => dot (Q x (WithLp.ofLp ((T l k).grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) μ ∧
      Rt l k φ = ∫ x, dot (Q x (WithLp.ofLp ((T l k).grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω
          p).grad x)) ∂μ) →
    ∃ k : ℕ → ℕ,
      let lamDiag := fun l => m l ((k l : ℝ) + 1) - fdx l
      let ℒdiag := fun l => F l + Rt l (k l)
      (∀ l,
        |((lamDiag l).totalVariation Set.univ).toReal - (lam.totalVariation Set.univ).toReal| ≤
            1 / ((l : ℝ) + 1) ∧
        (∀ i ≤ l, |(∫ᵛ x, tests i x ∂<•(lamDiag l)) - ∫ᵛ x, tests i x ∂<•lam| ≤ 1 / ((l : ℝ) + 1)) ∧
        ‖Rt l (k l) - Rw l‖ ≤ 1 / ((l : ℝ) + 1) ∧
        ∫ x, |trunc ((k l : ℝ) + 1) (by positivity) (w l x) - w l x| ∂μ ≤ 1 / ((l : ℝ) + 1)) ∧
      IsReassembledStrictApproximation P Ω hΩb hΩL p a lam ℒ G (fun l => T l (k l)) lamDiag
          ℒdiag := by
  intro μ M fdx admissible htests hdense hM hQ₁ hf hF hFt hℒ hw hv hd hdt hTvalue hT hstr hR hRw hRt
  let measures := fun l k : ℕ => m l ((k : ℝ) + 1) - fdx l
  let rerr := fun l k => ‖Rt l k - Rw l‖
  let verr := fun l k : ℕ => ∫ x, |trunc ((k : ℝ) + 1) (by positivity) (w l x) - w l x| ∂μ
  have hkTop : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hm (l : ℕ) : IsStrictlyConvergent P Ω hΩb (measures l) lam :=
    hstr l (fun k => (k : ℝ) + 1) (fun _ => by positivity) hkTop
  have htr (l : ℕ) := truncation_limits Ω p hp hpn (w l) (Dw l) (hw l) (T l) (hTvalue l)
  have hrl (l : ℕ) : Tendsto (Rt l) atTop (𝓝 (Rw l)) :=
    remainder_continuity P Ω p hp Q hQ M hM (hQ₁.mono fun _ hx z => (hx z).2)
      (fun k x => WithLp.ofLp ((T l k).grad x)) (Dw l)
      (fun k => (memSobolev_of_sobolevSpace (T l k)).2.1.aestronglyMeasurable.aemeasurable)
      (hw l).2.1.aestronglyMeasurable.aemeasurable (htr l).1 (Rt l) (Rw l)
      (fun k φ => (hRt l k φ).2) (hRw l)
  have hrerr (l : ℕ) : Tendsto (rerr l) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero (f := Rt l) (b := Rw l)).1 (hrl l)
  let heights := choose_strict_heights P Ω hΩb lam measures tests htests hdense
    hm rerr verr hrerr (fun l => (htr l).2)
  let k := Classical.choose heights
  have hk := (Classical.choose_spec heights).1
  have hstrict := (Classical.choose_spec heights).2
  have hdD (l : ℕ) : (fun x => WithLp.ofLp ((d l).grad x)) =ᵐ[μ]
      fun x => Dw l x - Dv x := by
    have hdiff := memSobolevLoc_sub le_rfl (to_local_jet (hw l)) (to_local_jet hv)
    have hlocal := memSobolevLoc_of_sobolevSpace Fact.out (d l)
    have hdiff' : MemSobolevLoc Ω 1 le_rfl (d l).value (fun x => Dw l x - Dv x) :=
      ⟨fun V hVc hV => (hdiff.1 V hVc hV).ae_eq
          (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hV) (hd l).symm),
        hdiff.2.1, hasWeakGradient_congr_ae hdiff.2.2 (hd l).symm (EventuallyEq.refl _ _)⟩
    exact weakGradient_ae_eq_of_memLpLoc hlocal hdiff'
  have hRwT := remainder_limit_from_gradient_difference P Ω p hp Q hQ M hM
    (hQ₁.mono fun _ hx z => (hx z).2) Dw Dv
    (fun l => (hw l).2.1.aestronglyMeasurable.aemeasurable) hv.2.1.aestronglyMeasurable.aemeasurable
    d hdt hdD Rw R hRw hR
  have hℒdiag : Tendsto (fun l => F l + Rt l (k l)) atTop (𝓝 ℒ) := by
    rw [hℒ]
    exact @diagonal_load_convergence ↥(P.testSubmodule Ω p)
      (Submodule.normedAddCommGroup (P.testSubmodule Ω p)) (Submodule.normedSpace
          (P.testSubmodule Ω p))
      F (fun l => Rt l (k l)) Rw ℒc R hFt hRwT (fun l => (hk l).2.2.1)
  refine ⟨k, hk, ?_⟩
  exact reassembled_sequence P Ω hΩb hΩc hΩL p a b Q G hG₀
    (hQ₁.mono fun _ hx z => (hx z).1) lam ℒ (fun l => m l ((k l : ℝ) + 1))
    f F (fun l => T l (k l)) (fun l => Rt l (k l)) hf hF (fun l => hT l (k l))
    (fun l => hRt l (k l)) hstrict hℒdiag

end PLaplace.Paper

end
