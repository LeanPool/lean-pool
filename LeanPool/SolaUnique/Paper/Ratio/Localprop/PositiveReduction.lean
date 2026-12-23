/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.CvLocal

import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Library.Common.Potential.SmoothCutoff
import LeanPool.SolaUnique.Library.Common.WeakGradient
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.Concentration
import LeanPool.SolaUnique.Library.Potential.PolarCarrier.Energy
import Mathlib.MeasureTheory.Integral.Regular

/-! # Localprop: Positive Reduction -/

public section

open Filter MeasureTheory Set Topology PLaplace.DMOP
open scoped CompactlySupported NNReal ENNReal

namespace PLaplace.Paper

private noncomputable def restrictDatum {n : ℕ} {D Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (h : D ≤ Q) (m : Radon.LocalSigned Q) : Radon.LocalSigned D := by
  let e := (TopologicalSpace.Opens.isOpenEmbedding_of_le h)
  let _ := m.pos_lf
  let _ := m.neg_lf
  have := IsFiniteMeasureOnCompacts.comap' m.pos e.continuous e.measurableEmbedding
  have := IsFiniteMeasureOnCompacts.comap' m.neg e.continuous e.measurableEmbedding
  refine ⟨m.pos.comap (inclusion h), m.neg.comap (inclusion h), inferInstance, inferInstance, ?_⟩
  let S := m.singular.nullSet
  refine ⟨inclusion h ⁻¹' S, e.measurableEmbedding.measurable m.singular.measurableSet_nullSet,
    ?_, ?_⟩
  · rw [e.measurableEmbedding.comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) m.singular.measure_nullSet
  · rw [← preimage_compl, e.measurableEmbedding.comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) m.singular.measure_compl_nullSet

private def negDatum {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (m : Radon.LocalSigned Q) : Radon.LocalSigned Q :=
  ⟨m.neg, m.pos, m.neg_lf, m.pos_lf, m.singular.symm⟩

private theorem extended_test {n : ℕ} {D Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hle : D ≤ Q) (φ : C_c(D, ℝ)) :
    ∃ ψ : C_c(Q, ℝ), (∀ x : D, ψ (inclusion hle x) = φ x) ∧
      ∀ x : Q, x ∉ range (inclusion hle) → ψ x = 0 := by
  classical
  let e := TopologicalSpace.Opens.isOpenEmbedding_of_le hle
  let ψ := (inclusion hle).extend (φ : D → ℝ) 0
  have heq : ψ ∘ inclusion hle = φ := Function.extend_comp e.injective _ _
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.extend_zero e.continuous
  have hψ : Continuous ψ := by
    apply continuous_of_tsupport
    intro x hx
    obtain ⟨y, -, rfl⟩ := φ.hasCompactSupport.tsupport_extend_zero_subset e.continuous hx
    rw [← e.continuousAt_iff, heq]
    exact φ.continuous.continuousAt
  refine ⟨⟨⟨ψ, hψ⟩, hψc⟩, congrFun heq, ?_⟩
  exact fun x hx => Function.extend_apply' _ _ _ hx

private theorem integral_of_restriction {n : ℕ} {D Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hle : D ≤ Q) (μ : Measure Q) {ψ : Q → ℝ}
    (hψ : ∀ x : Q, x ∉ range (inclusion hle) → ψ x = 0) :
    ∫ x : D, ψ (inclusion hle x) ∂(μ.comap (inclusion hle)) = ∫ x : Q, ψ x ∂μ := by
  have e : MeasurableEmbedding (inclusion hle : D → Q) :=
    (TopologicalSpace.Opens.isOpenEmbedding_of_le hle).measurableEmbedding
  calc
    _ = ∫ x, ψ x ∂((μ.comap (inclusion hle : D → Q)).map (inclusion hle)) :=
      (e.integral_map ψ).symm
    _ = ∫ x in range (inclusion hle : D → Q), ψ x ∂μ := by rw [e.map_comap]; rfl
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hψ

private theorem limit_measure_restrict {n I J : ℕ} {D Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hle : D ≤ Q) (idx : Fin J → Fin I) (j₀ : ℕ)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (m : Radon.LocalSigned Q)
    (hm : IsLocalFluxLimitMeasure Q mSeq m) :
    IsLocalFluxLimitMeasure D (fun i j => restrictDatum hle (mSeq (idx i) (j + j₀)))
      (restrictDatum hle m) := by
  intro i φ
  obtain ⟨ψ, heq, hzero⟩ := extended_test hle φ
  have htest (μ : Measure Q) :
      ∫ x : D, φ x ∂(μ.comap (inclusion hle)) = ∫ x : Q, ψ x ∂μ := by
    exact (integral_congr_ae (ae_of_all _ fun x => (heq x).symm)).trans
      (integral_of_restriction hle μ hzero)
  change Tendsto (fun j => (∫ x : D, φ x ∂((mSeq (idx i) (j + j₀)).pos.comap (inclusion hle))) -
    ∫ x : D, φ x ∂((mSeq (idx i) (j + j₀)).neg.comap (inclusion hle))) atTop
    (𝓝 ((∫ x : D, φ x ∂(m.pos.comap (inclusion hle))) -
      ∫ x : D, φ x ∂(m.neg.comap (inclusion hle))))
  simp_rw [htest]
  exact (hm (idx i) ψ).comp (tendsto_add_atTop_nat j₀)

private def LimitBounds {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (vs : ℕ → (Fin n → ℝ) → ℝ)
    (v : (Fin n → ℝ) → ℝ) (G : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
    MemSobolevLoc Q s hs v H ∧
    ∀ V : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
      closure (V : Set (Fin n → ℝ)) ⊆ Q →
      let μ := volume.restrict (V : Set (Fin n → ℝ))
      Tendsto (fun j => eLpNorm (vs j - v) (ENNReal.ofReal s) μ) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => len (G j x - H x)) (ENNReal.ofReal s) μ) atTop (𝓝 0)) ∧
  ∀ (k : ℝ), 0 < k → ∀ (x₀ : Fin n → ℝ) (r : ℝ), 0 < r →
    closure (euclidBall x₀ r : Set (Fin n → ℝ)) ⊆ Q →
    (⨆ j : ℕ, ∫⁻ x in (euclidBall x₀ r : Set (Fin n → ℝ)),
      ENNReal.ofReal (len (if |vs j x| < k then G j x else 0) ^ p)) < ⊤

private theorem restrict_limit_bounds {n : ℕ}
    {D Q : TopologicalSpace.Opens (Fin n → ℝ)} (hle : D ≤ Q)
    {p : ℝ} {hp : 2 < p} {hpn : p < n} {vs : ℕ → (Fin n → ℝ) → ℝ}
    {v : (Fin n → ℝ) → ℝ} {G : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (j₀ : ℕ) (hv : LimitBounds Q p hp hpn vs v G H) :
    LimitBounds D p hp hpn (fun j => vs (j + j₀)) v (fun j => G (j + j₀)) H := by
  obtain ⟨hconv, htr⟩ := hv
  constructor
  · intro s hs hsStar
    obtain ⟨hV, hlim⟩ := hconv s hs hsStar
    refine ⟨PC1_memSobolevLoc_mono hle hV, ?_⟩
    intro V hVc hVD
    obtain ⟨hv, hG⟩ := hlim V hVc (hVD.trans hle)
    exact ⟨hv.comp (tendsto_add_atTop_nat j₀), hG.comp (tendsto_add_atTop_nat j₀)⟩
  · intro k hk x r hr hbr
    exact (iSup_le fun j => le_iSup_of_le (j + j₀) le_rfl).trans_lt
      (htr k hk x r hr (hbr.trans hle))

private theorem truncate_family_limit {n : ℕ}
    {D Q : TopologicalSpace.Opens (Fin n → ℝ)} (hle : D ≤ Q)
    {p : ℝ} {hp : 2 < p} {hpn : p < n} {vs : ℕ → (Fin n → ℝ) → ℝ}
    {v : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (j₀ : ℕ) (hv : IsLocalFluxLimit Q p hp hpn vs v H) :
    IsLocalFluxLimit D p hp hpn (fun j => vs (j + j₀)) v H := by
  obtain ⟨G, hG, hdata⟩ := hv
  exact ⟨fun j => G (j + j₀), fun j => PC1_memSobolevLoc_mono hle (hG (j + j₀)),
    restrict_limit_bounds hle j₀ hdata⟩

private theorem negate_limit_bounds {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 2 < p} {hpn : p < n} {vs : ℕ → (Fin n → ℝ) → ℝ}
    {v : (Fin n → ℝ) → ℝ} {G : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : LimitBounds Q p hp hpn vs v G H) :
    LimitBounds Q p hp hpn (fun j x => -vs j x) (fun x => -v x)
      (fun j x => -G j x) (fun x => -H x) := by
  obtain ⟨hconv, htr⟩ := hv
  constructor
  · intro s hs hsStar
    obtain ⟨hV, hl⟩ := hconv s hs hsStar
    refine ⟨memSobolevLoc_neg hV, ?_⟩
    intro V hVc hVQ
    obtain ⟨hlv, hlG⟩ := hl V hVc hVQ
    constructor
    · convert hlv using 2 with j
      rw [show (fun x => -vs j x) - (fun x => -v x) = -(vs j - v) by
        funext x; simp [Pi.sub_apply, Pi.neg_apply]; ring, eLpNorm_neg]
    · convert hlG using 2 with j
      congr 1
      funext x
      rw [show -G j x - -H x = -(G j x - H x) by abel, len_neg]
  · intro k hk x r hr hB
    have he (j : ℕ) (y : Fin n → ℝ) :
        len (if |-vs j y| < k then -G j y else 0) =
          len (if |vs j y| < k then G j y else 0) := by
      rw [abs_neg]
      split_ifs
      · exact len_neg _
      · rfl
    simpa only [he] using htr k hk x r hr hB

private theorem negate_limit {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 2 < p} {hpn : p < n} {vs : ℕ → (Fin n → ℝ) → ℝ}
    {v : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : IsLocalFluxLimit Q p hp hpn vs v H) :
    IsLocalFluxLimit Q p hp hpn (fun j x => -vs j x) (fun x => -v x) (fun x => -H x) := by
  obtain ⟨G, hG, hdata⟩ := hv
  exact ⟨fun j x => -G j x, fun j => memSobolevLoc_neg (hG j), negate_limit_bounds hdata⟩

private theorem finite_ball_comap {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (μ : Measure Q) [IsLocallyFiniteMeasure μ] (x : Fin n → ℝ) (r : ℝ)
    (hB : closure (euclidBall x r : Set (Fin n → ℝ)) ⊆ Q) :
    IsFiniteMeasure (μ.comap (inclusion (subset_closure.trans hB) : euclidBall x r → Q)) := by
  let hle : euclidBall x r ≤ Q := subset_closure.trans hB
  have hK : IsCompact ((Subtype.val : Q → Fin n → ℝ) ⁻¹' closure (euclidBall x r : Set (Fin n →
      ℝ))) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset
      (fun y hy => ⟨⟨y, hB hy⟩, rfl⟩)]
    exact (Metric.isBounded_ball.subset (euclidBall_subset_ball x r)).isCompact_closure
  refine ⟨?_⟩
  rw [(TopologicalSpace.Opens.isOpenEmbedding_of_le hle).measurableEmbedding.comap_apply]
  exact (measure_mono (by
    rintro _ ⟨y, _, rfl⟩
    exact subset_closure y.property)).trans_lt (hK.measure_lt_top (μ := μ))

private theorem restriction_preserves_L {n I J : ℕ} {D Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hle : D ≤ Q) {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hI : 1 ≤ I) (hJ : 1 ≤ J)
    (idx : Fin J → Fin I) (j₀ : ℕ)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vs : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vs) :
    SatisfiesLocalFluxAssumptions D p hp hpn b J hJ
      (fun i j => restrictDatum hle (mSeq (idx i) (j + j₀))) (fun i j => vs (idx i) (j + j₀)) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  obtain ⟨hb, G, hG, heq, ⟨m, hm⟩, v, H, hv⟩ := hL
  refine ⟨hb.mono hle, fun i j => G (idx i) (j + j₀),
    fun i j => PC1_memSobolevLoc_mono hle (hG _ _), ?_,
    ⟨restrictDatum hle m, limit_measure_restrict hle idx j₀ mSeq m hm⟩, ?_⟩
  · intro i j
    let mj := mSeq (idx i) (j + j₀)
    let e := TopologicalSpace.Opens.isOpenEmbedding_of_le hle
    obtain ⟨hball, hweak⟩ := heq (idx i) (j + j₀)
    constructor
    · intro x r hr hDr
      have hB : euclidBall x r ≤ D := subset_closure.trans hDr
      let g := TopologicalSpace.Opens.isOpenEmbedding_of_le hB
      have hcomp (μ : Measure Q) : (μ.comap (inclusion hle)).comap (inclusion hB) =
          μ.comap (inclusion (hB.trans hle)) := by
        rw [Measure.comap_comap g.measurableEmbedding.measurableSet_image'
          e.injective e.measurableEmbedding.measurableSet_image']
        rfl
      have horig := hball x r hr (hDr.trans hle)
      have := mj.pos_lf
      have := mj.neg_lf
      have := finite_ball_comap mj.pos x r (hDr.trans hle)
      have := finite_ball_comap mj.neg x r (hDr.trans hle)
      have : IsFiniteMeasure ((mj.pos.comap (inclusion hle)).comap (inclusion hB)) :=
        (hcomp mj.pos).symm ▸ finite_ball_comap mj.pos x r (hDr.trans hle)
      have : IsFiniteMeasure ((mj.neg.comap (inclusion hle)).comap (inclusion hB)) :=
        (hcomp mj.neg).symm ▸ finite_ball_comap mj.neg x r (hDr.trans hle)
      change IsBallEnergyMeasure x r hr p
        (((mj.pos.comap (inclusion hle)).comap (inclusion hB)).toSignedMeasure -
        ((mj.neg.comap (inclusion hle)).comap (inclusion hB)).toSignedMeasure)
      rw [Measure.toSignedMeasure_congr (hcomp mj.pos), Measure.toSignedMeasure_congr (hcomp
          mj.neg)]
      exact horig
    · intro φ hφ
      have hφQ : Problem.dirichlet.IsSmoothTest Q φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hle⟩
      obtain ⟨hi, hI⟩ := hweak φ hφQ
      have hzero : ∀ x : Q, x ∉ range (inclusion hle) → φ x = 0 := by
        intro x hx
        refine image_eq_zero_of_notMem_tsupport fun hx' => hx ?_
        exact ⟨⟨x, hφ.2.2 hx'⟩, Subtype.ext rfl⟩
      refine ⟨hi.mono_set hle, ?_⟩
      change ∫ x in (D : Set (Fin n → ℝ)), _ = (∫ x : D, φ x ∂(mj.pos.comap (inclusion hle))) -
          ∫ x : D, φ x ∂(mj.neg.comap (inclusion hle))
      rw [integral_of_restriction hle mj.pos hzero, integral_of_restriction hle mj.neg hzero,
        ← hI]
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hle
      intro x hx
      simp [smoothGradient, fderiv_eq_zero_of_notMem hφ.2.2 hx.2, dot]
  · refine ⟨fun i => v (idx i), fun i => H (idx i), ?_⟩
    intro i
    exact restrict_limit_bounds hle j₀ (hv (idx i))

private theorem negate_vague {n I : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {mSeq : Fin I → ℕ → Radon.LocalSigned Q} {m : Radon.LocalSigned Q}
    (hm : IsLocalFluxLimitMeasure Q mSeq m) :
    IsLocalFluxLimitMeasure Q (fun i j => negDatum (mSeq i j)) (negDatum m) := by
  intro i φ
  simpa only [neg_sub, negDatum] using (hm i φ).neg

private theorem energy_neg {n : ℕ} {x : Fin n → ℝ} {r p : ℝ} {hr : 0 < r}
    [Fact (1 ≤ p)] {κ : SignedMeasure (euclidBall x r : Set (Fin n → ℝ))}
    (h : IsBallEnergyMeasure x r hr p κ) : IsBallEnergyMeasure x r hr p (-κ) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun φ hφ => ?_⟩
  obtain ⟨w, hw, hwi, hwle⟩ := hC φ hφ
  refine ⟨w, hw, hwi.neg_vectorMeasure, ?_⟩
  have he : |∫ᵛ y, φ (y : Fin n → ℝ) ∂<•(-κ)| =
      |∫ᵛ y, φ (y : Fin n → ℝ) ∂<•κ| := by
    rw [VectorMeasure.integral_neg_vectorMeasure, abs_neg]
  exact he.trans_le hwle

private theorem negate_L {n I : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {hI : 1 ≤ I}
    {mSeq : Fin I → ℕ → Radon.LocalSigned Q} {vs : Fin I → ℕ → (Fin n → ℝ) → ℝ}
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vs) :
    SatisfiesLocalFluxAssumptions Q p hp hpn (conjugateField b) I hI
      (fun i j => negDatum (mSeq i j)) (fun i j x => -vs i j x) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  obtain ⟨⟨ν, Λ, hb⟩, G, hG, heq, ⟨m, hm⟩, v, H, hv⟩ := hL
  have hf := fieldlem Q p hp hpn ν Λ b hb
  refine ⟨⟨ν, Λ, hf.2.1.1⟩, fun i j x => -G i j x, fun i j => memSobolevLoc_neg (hG i j),
    ?_, ⟨negDatum m, negate_vague hm⟩, ⟨fun i x => -v i x, fun i x => -H i x, ?_⟩⟩
  · intro i j
    obtain ⟨hball, hweak⟩ := heq i j
    constructor
    · intro x r hr hB
      have := (mSeq i j).pos_lf
      have := (mSeq i j).neg_lf
      have := finite_ball_comap (mSeq i j).pos x r hB
      have := finite_ball_comap (mSeq i j).neg x r hB
      change IsBallEnergyMeasure x r hr p
        (((mSeq i j).neg.comap (inclusion (subset_closure.trans hB))).toSignedMeasure -
          ((mSeq i j).pos.comap (inclusion (subset_closure.trans hB))).toSignedMeasure)
      let a := ((mSeq i j).pos.comap (inclusion (subset_closure.trans hB))).toSignedMeasure
      let d := ((mSeq i j).neg.comap (inclusion (subset_closure.trans hB))).toSignedMeasure
      have hh : IsBallEnergyMeasure x r hr p (-(a - d)) := energy_neg (hball x r hr hB)
      exact (neg_sub a d) ▸ hh
    · intro φ hφ
      obtain ⟨hi, he⟩ := hweak φ hφ
      refine ⟨?_, ?_⟩
      · simpa only [conjugateField, neg_neg, dot_neg_left] using (hi.neg : IntegrableOn (fun x
          => -dot (b x (G i j x))
          (WithLp.ofLp (smoothGradient φ x))) (Q : Set (Fin n → ℝ)))
      · simpa only [conjugateField, neg_neg, dot_neg_left, integral_neg, neg_sub, negDatum]
          using congrArg Neg.neg he
  · intro i
    exact negate_limit_bounds (hv i)

private theorem recession_mono {n : ℕ} {D Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hle : D ≤ Q) (hrec : IsCenteredFieldWithRecessionRate Q p hp hpn b) :
    IsCenteredFieldWithRecessionRate D p hp hpn b := by
  obtain ⟨ν, Λ, hν, hνΛ, hb, A, E, ω, heq, hA, hE, hAhom, hbdd, hant, hnon, hr, hI⟩ := hrec
  have hμ : volume.restrict (D : Set (Fin n → ℝ)) ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hle le_rfl
  refine ⟨ν, Λ, hν, hνΛ, ?_, A, E, ω, fun x hx => heq x (hle hx), ?_, ?_,
    ae_mono hμ hAhom, hbdd, hant, hnon, ae_mono hμ hr, hI⟩
  · exact ⟨⟨fun z => (hb.1.1 z).mono_measure hμ, ae_mono hμ hb.1.2⟩,
      hb.2.1, hb.2.2.1, hb.2.2.2.1, ae_mono hμ hb.2.2.2.2⟩
  · exact ⟨fun z => (hA.1 z).mono_measure hμ, ae_mono hμ hA.2⟩
  · exact ⟨fun z => (hE.1 z).mono_measure hμ, ae_mono hμ hE.2⟩

private theorem recession_neg {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hrec : IsCenteredFieldWithRecessionRate Q p hp hpn b) :
    IsCenteredFieldWithRecessionRate Q p hp hpn (conjugateField b) := by
  obtain ⟨ν, Λ, hν, hνΛ, hb, A, E, ω, heq, hA, hE, hAhom, hbdd, hant, hnon, hr, hI⟩ := hrec
  have hhom : SatisfiesHomogeneity Q p hp hpn (ν / 2) Λ (half_pos hν)
      ((half_lt_self hν).trans_le hνΛ.le) A := by
    filter_upwards [hAhom] with x hx z z₁ z₂ t ht
    obtain ⟨h₁, h₂, h₃⟩ := hx z z₁ z₂ t ht
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith : ν / 2 ≤ ν)
      (Real.rpow_nonneg (len_nonneg _) _)).trans h₁, h₂, h₃⟩
  have hsharp : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z₁ z₂,
      ν * len (z₁ - z₂) ^ p ≤ dot (A x z₁ - A x z₂) (z₁ - z₂) := by
    filter_upwards [hAhom] with x hx z₁ z₂
    exact (hx 0 z₁ z₂ 0 le_rfl).1
  have hf := fieldlem Q p hp hpn ν Λ b hb
  obtain ⟨heq', hA', hE', hAhom', hsharp', hbdd', hant', hnon', hr', hI'⟩ :=
    (hf.2.2.2 A E ω ⟨heq, hA, hE, hhom, hsharp, hbdd, hant, hnon, hr, hI⟩).2.1
  refine ⟨ν, Λ, hν, hνΛ, hf.2.1.1, conjugateField A, conjugateField E, ω,
    heq', hA', hE', ?_, hbdd', hant', hnon', hr', hI'⟩
  filter_upwards [hAhom', hsharp'] with x hx hs z z₁ z₂ t ht
  exact ⟨hs z₁ z₂, (hx z z₁ z₂ t ht).2⟩

private theorem nonnegative_limit {n I : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {mSeq : Fin I → ℕ → Radon.LocalSigned Q} {m : Radon.LocalSigned Q}
    (i : Fin I) (hpos : ∀ j, (mSeq i j).neg = 0) (hm : IsLocalFluxLimitMeasure Q mSeq m) :
    m.neg = 0 := by
  have := m.pos_lf
  have := m.neg_lf
  have htest : ∀ φ : C_c(Q, ℝ), (∀ x, 0 ≤ φ x) →
      ∫ x, φ x ∂m.neg ≤ ∫ x, φ x ∂m.pos := by
    intro φ hφ
    apply sub_nonneg.mp
    refine ge_of_tendsto' (hm i φ) (fun j => ?_)
    rw [hpos j, integral_zero_measure, sub_zero]
    exact integral_nonneg hφ
  have hle : m.neg ≤ m.pos := by
    apply Measure.le_iff.2
    intro S hS
    rw [hS.measure_eq_iSup_isCompact m.neg]
    refine iSup_le fun K => iSup_le fun hKS => iSup_le fun hK => ?_
    have hk : m.neg K ≤ m.pos K := by
      rw [hK.measure_eq_biInf_integral_hasCompactSupport m.pos]
      refine le_iInf fun f => le_iInf fun hfc => le_iInf fun hfK => le_iInf fun hf1 =>
        le_iInf fun hfn => ?_
      calc
        m.neg K ≤ ENNReal.ofReal (∫ x, f x ∂m.neg) :=
          (hfc.integrable_of_hasCompactSupport hfK).measure_le_integral
            (ae_of_all _ hfn) (fun x hx => by simpa using (hf1 hx).ge)
        _ ≤ _ := ENNReal.ofReal_le_ofReal (htest ⟨⟨f, hfc⟩, hfK⟩ hfn)
    exact hk.trans (measure_mono hKS)
  exact (Measure.MutuallySingular.self_iff _).1 (m.singular.mono hle le_rfl)

private theorem restrict_alternatives {n : ℕ} {D Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hle : D ≤ Q) (m : Radon.LocalSigned Q)
    (h : (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
      m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) ∨
      (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) →
        m.pos E = 0 ∧ m.neg E = 0)) :
    (∃ N : Set D, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
      (restrictDatum hle m).pos Nᶜ = 0 ∧ (restrictDatum hle m).neg Nᶜ = 0) ∨
      (∀ E : Set D, MeasurableSet E → IsPolar p (Subtype.val '' E) →
        (restrictDatum hle m).pos E = 0 ∧ (restrictDatum hle m).neg E = 0) := by
  let e := (TopologicalSpace.Opens.isOpenEmbedding_of_le hle).measurableEmbedding
  have himg (E : Set D) :
      (Subtype.val : Q → Fin n → ℝ) '' (inclusion hle '' E) = Subtype.val '' E :=
    image_image _ _ _
  rcases h with ⟨N, hNm, hNp, hpos, hneg⟩ | hd
  · left
    refine ⟨inclusion hle ⁻¹' N, e.measurable hNm, ?_, ?_, ?_⟩
    · apply isPolar_mono _ hNp
      rintro x ⟨y, hy, rfl⟩
      exact ⟨inclusion hle y, hy, rfl⟩
    · change m.pos.comap (inclusion hle) _ = 0
      rw [← preimage_compl, e.comap_apply]
      exact measure_mono_null (image_preimage_subset _ _) hpos
    · change m.neg.comap (inclusion hle) _ = 0
      rw [← preimage_compl, e.comap_apply]
      exact measure_mono_null (image_preimage_subset _ _) hneg
  · right
    intro E hEm hEp
    obtain ⟨hp0, hn0⟩ := hd _ (e.measurableSet_image' hEm) (by rwa [himg])
    exact ⟨(e.comap_apply ..).trans hp0, (e.comap_apply ..).trans hn0⟩

/-- `localprop#positive-reduction`: restrict to a pair, an interior patch,
and a common tail. Conjugation for the negative sign makes the data nonnegative and preserves
the integrands in the local comparison inequality. -/
theorem localprop.positive_reduction {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 2 ≤ I)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I (by omega) mSeq vSeq)
    (hrec : IsCenteredFieldWithRecessionRate Q p hp hpn b)
    (m : Radon.LocalSigned Q) (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (v : Fin 2 → (Fin n → ℝ) → ℝ) (H : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ))
    (hv : ∀ i : Fin 2, IsLocalFluxLimit Q p hp hpn (vSeq ⟨i.val, by omega⟩) (v i) (H i))
    (k : ℝ) (hk : 0 < k) (η : (Fin n → ℝ) → ℝ) (hηc : HasCompactSupport η)
    (hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ))) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    (∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (D : Set (Fin n → ℝ))) →
      closure (D : Set (Fin n → ℝ)) ⊆ Q →
      ∃ jD : ℕ, ∀ i : Fin I, i.val < 2 → ∀ j : ℕ, jD ≤ j →
        (σ = 1 → (mSeq i j).neg (Subtype.val ⁻¹' (D : Set (Fin n → ℝ))) = 0) ∧
        (σ = -1 → (mSeq i j).pos (Subtype.val ⁻¹' (D : Set (Fin n → ℝ))) = 0)) →
    ((∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) ∨
      (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) →
        m.pos E = 0 ∧ m.neg E = 0)) →
    ∃ (Q' D : TopologicalSpace.Opens (Fin n → ℝ)),
      tsupport η ⊆ Q' ∧
      IsCompact (closure (Q' : Set (Fin n → ℝ))) ∧ closure (Q' : Set (Fin n → ℝ)) ⊆ D ∧
      IsCompact (closure (D : Set (Fin n → ℝ))) ∧
      ∃ hDQ : closure (D : Set (Fin n → ℝ)) ⊆ Q, ∃ j₀ : ℕ,
      let incl : D → Q := inclusion (subset_closure.trans hDQ)
      let b' := if σ = 1 then b else conjugateField b
      let vs' : Fin 2 → ℕ → (Fin n → ℝ) → ℝ :=
        fun i j x => σ * vSeq ⟨i.val, by omega⟩ (j + j₀) x
      let v' := fun i x => σ * v i x
      let H' := fun i x => σ • H i x
      ∃ (ms' : Fin 2 → ℕ → Radon.LocalSigned D) (m' : Radon.LocalSigned D),
        (∀ i : Fin 2, ∀ j : ℕ,
          let a := mSeq ⟨i.val, by omega⟩ (j + j₀)
          (ms' i j).pos = (if σ = 1 then a.pos else a.neg).comap incl ∧
          (ms' i j).neg = (if σ = 1 then a.neg else a.pos).comap incl) ∧
        m'.pos = (if σ = 1 then m.pos else m.neg).comap incl ∧
        m'.neg = (if σ = 1 then m.neg else m.pos).comap incl ∧
        SatisfiesLocalFluxAssumptions D p hp hpn b' 2 (by omega) ms' vs' ∧
        IsCenteredFieldWithRecessionRate D p hp hpn b' ∧
        IsLocalFluxLimitMeasure D ms' m' ∧
        (∀ i, IsLocalFluxLimit D p hp hpn (vs' i) (v' i) (H' i)) ∧
        (∀ i j, (ms' i j).neg = 0) ∧ m'.neg = 0 ∧
        ((∃ N : Set D, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
            m'.pos Nᶜ = 0 ∧ m'.neg Nᶜ = 0) ∨
          (∀ E : Set D, MeasurableSet E → IsPolar p (Subtype.val '' E) →
            m'.pos E = 0 ∧ m'.neg E = 0)) ∧
        ∀ x,
          let w := v 0 x - v 1 x
          let dw := H 0 x - H 1 x
          let F := b x (H 0 x) - b x (H 1 x)
          let w' := v' 0 x - v' 1 x
          let dw' := H' 0 x - H' 1 x
          let F' := b' x (H' 0 x) - b' x (H' 1 x)
          w' = σ * w ∧ F' = σ • F ∧
          η x * (if |w'| < k then dot F' dw' else 0) =
            η x * (if |w| < k then dot F dw else 0) ∧
          trunc k hk w' * dot F' (WithLp.ofLp (smoothGradient η x)) =
            trunc k hk w * dot F (WithLp.ofLp (smoothGradient η x)) := by
  classical
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro σ hσ ht ha
  obtain ⟨D, hKD, hDc, hDQ⟩ := exists_open_between_compact_and_open hηc hηQ
  obtain ⟨Q', hKQ', hQ'c, hQ'D⟩ := exists_open_between_compact_and_open hηc hKD
  obtain ⟨j₀, hj₀⟩ := ht D hDc hDQ
  let hle : D ≤ Q := subset_closure.trans hDQ
  let idx : Fin 2 → Fin I := fun i => ⟨i.val, by omega⟩
  let ms := fun i j => restrictDatum hle (mSeq (idx i) (j + j₀))
  let m₀ := restrictDatum hle m
  have hl := restriction_preserves_L hle (by omega) (by omega) idx j₀ mSeq vSeq hL
  have hr := recession_mono hle hrec
  have hmv := limit_measure_restrict hle idx j₀ mSeq m hm
  have hvv i := truncate_family_limit hle j₀ (hv i)
  have hc := restrict_alternatives hle m ha
  have hzero (μ : Measure Q) (hμ : μ (Subtype.val ⁻¹' (D : Set (Fin n → ℝ))) = 0) :
      μ.comap (inclusion hle) = 0 := by
    rw [← Measure.measure_univ_eq_zero,
      (TopologicalSpace.Opens.isOpenEmbedding_of_le hle).measurableEmbedding.comap_apply]
    apply measure_mono_null _ hμ
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  refine ⟨Q', D, hKQ', hQ'c, hQ'D, hDc, hDQ, j₀, ?_⟩
  rcases hσ with rfl | rfl
  · have hpos : ∀ i j, (ms i j).neg = 0 := fun i j =>
      hzero _ ((hj₀ (idx i) i.isLt (j + j₀) (by omega)).1 rfl)
    simp only [one_mul, one_smul, ite_true]
    exact ⟨ms, m₀, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, hl, hr, hmv, hvv, hpos,
      nonnegative_limit 0 (hpos 0) hmv, hc, fun _ => ⟨trivial, trivial, trivial, trivial⟩⟩
  · have hpos : ∀ i j, (negDatum (ms i j)).neg = 0 := fun i j =>
      hzero _ ((hj₀ (idx i) i.isLt (j + j₀) (by omega)).2 rfl)
    have hmn := negate_vague hmv
    have hc' : (∃ N : Set D, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
          (negDatum m₀).pos Nᶜ = 0 ∧ (negDatum m₀).neg Nᶜ = 0) ∨
        (∀ E : Set D, MeasurableSet E → IsPolar p (Subtype.val '' E) →
          (negDatum m₀).pos E = 0 ∧ (negDatum m₀).neg E = 0) := by
      simpa only [negDatum, and_comm] using hc
    simp only [show (-1 : ℝ) ≠ 1 by norm_num, ite_false, neg_one_mul, neg_one_smul]
    refine ⟨fun i j => negDatum (ms i j), negDatum m₀, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl,
      negate_L hl, recession_neg hr, hmn, fun i => negate_limit (hvv i), hpos,
      nonnegative_limit 0 (hpos 0) hmn, hc', ?_⟩
    intro x
    simp only [conjugateField, neg_neg]
    rw [show -v 0 x - -v 1 x = -(v 0 x - v 1 x) by ring,
      show -H 0 x - -H 1 x = -(H 0 x - H 1 x) by abel,
      show -b x (H 0 x) - -b x (H 1 x) = -(b x (H 0 x) - b x (H 1 x)) by abel]
    simp only [abs_neg, dot_neg_left, DE1_dot_neg_right, neg_neg, DE1_trunc_neg, neg_mul_neg,
        and_self]

end PLaplace.Paper

end
