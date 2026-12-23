/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.L1
public import LeanPool.SolaUnique.Paper.Ratio.UVS
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
import LeanPool.SolaUnique.Paper.Flux.LEq2
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityRepresentatives
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives
import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.FiniteEnergyTesting
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Linear truncated energy (`lem:super#linear-energy`)

Clause (su2) of Lemma `lem:super`: "For every
compact set `K ⊂ Q` there exists a constant `C_K` such that
`∫_K |DT_H(v_j)|^p dx ≤ C_K H` for all `j ∈ ℕ` and `H > 0`, and therefore `∫_K |DT_H(v)|^p dx ≤
C_K H`."

The clause (su2) of `lem_super`, word for word, with the hypotheses it uses: (L)
(`SatisfiesLocalFluxAssumptions`, which contains (L2)) with `m_{i,j} ≥ 0`, the fixed index `i` and
the limit `v = v_i` of (L3) with weak gradient `Dv` (`IsLocalFluxLimit`). The limit measure `m`
of `lem_super` does not enter. `C_K` is chosen after `K` and before `j` and `H`.
`|DT_H(·)|` is read through any weak gradient of the truncation in `W^{1,1}_loc(Q)`, and the
integrability on `K` is part of the conclusion.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ContDiff CompactlySupported

namespace PLaplace.Paper

private theorem bounded_truncation_test {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 1 ≤ p) {w φ : (Fin n → ℝ) → ℝ} {Dw : (Fin n → ℝ) → Fin n → ℝ}
    (hw : MemSobolevLoc Q p hp w Dw) {H : ℝ} (hwB : ∀ x, |w x| ≤ H)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφQ : tsupport φ ⊆ (Q : Set _)) :
    MemSobolev Q p hp (fun x => w x * φ x)
      (fun x => w x • (fun l => fderiv ℝ φ x (Pi.single l 1)) + φ x • Dw x) ∧
    MemLp (fun x => w x * φ x) ⊤ (volume.restrict (Q : Set _)) := by
  let Dφ (x : Fin n → ℝ) (l : Fin n) := fderiv ℝ φ x (Pi.single l 1)
  have hDφc : Continuous Dφ :=
    continuous_pi fun l => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφ0 {x : Fin n → ℝ} (hx : x ∉ tsupport φ) : Dφ x = 0 := by
    funext l
    simp [Dφ, fderiv_of_notMem_tsupport ℝ hx]
  have hDφs : HasCompactSupport Dφ := HasCompactSupport.intro hφc (fun _ => hDφ0)
  have hφJ : MemSobolevLoc Q p hp φ Dφ := P4_memSobolevLoc hp
    ((hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hφc).restrict _)
    ((hDφc.memLp_of_hasCompactSupport (μ := volume) hDφs).restrict _)
    (hasWeakGradient_of_contDiff hφ)
  obtain ⟨hprod, htop⟩ := bounded_mul_locJet hp hw hφJ
    (fun V hVc hVQ => memLp_top_of_bound (hw.1 V hVc hVQ).aestronglyMeasurable H
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hwB x))
    (fun V _ _ => (hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hφc).restrict V)
  obtain ⟨V, hKV, hVc, hVQ⟩ := exists_open_between_compact_and_open hφc hφQ
  have h₀ x (hx : x ∉ (V : Set _)) : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx
      (hKV h))
  have h₁ x (hx : x ∉ (V : Set _)) : w x * φ x = 0 := by rw [h₀ x hx, mul_zero]
  have h₂ x (hx : x ∉ (V : Set _)) : w x • Dφ x + φ x • Dw x = 0 := by
    rw [hDφ0 (fun h => hx (hKV h)), h₀ x hx, smul_zero, zero_smul, add_zero]
  have hz : MemLp (fun x => w x * φ x) (ENNReal.ofReal p)
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    memLp_of_vanish (Q : Set (Fin n → ℝ)) V.isOpen.measurableSet (hprod.1 V hVc hVQ) h₁
  have hd : MemLp (fun x => w x • Dφ x + φ x • Dw x) (ENNReal.ofReal p)
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    memLp_of_vanish (Q : Set (Fin n → ℝ)) V.isOpen.measurableSet (hprod.2.1 V hVc hVQ) h₂
  have htopQ : MemLp (fun x => w x * φ x) ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) :=
    memLp_of_vanish (Q : Set (Fin n → ℝ)) V.isOpen.measurableSet (htop V hVc hVQ) h₁
  change MemSobolev Q p hp (fun x => w x * φ x) (fun x => w x • Dφ x + φ x • Dw x) ∧ _
  exact ⟨⟨hz, hd, hprod.2.2⟩, htopQ⟩

private theorem integrable_length_power {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 0 < p) {hp1 : 1 ≤ p} {G : (Fin n → ℝ) → Fin n → ℝ}
    (hG : MemLpLoc Q p hp1 G) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKQ : K ⊆ (Q : Set (Fin n → ℝ))) :
    IntegrableOn (fun x => len (G x) ^ p) K := by
  have h := (memLp_len (memLp_of_isCompact hG hK hKQ)).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  change Integrable (fun x => len (G x) ^ p) (volume.restrict K)
  simpa only [ENNReal.toReal_ofReal hp.le, norm_len] using h

private theorem truncate_gradient_ae_limit {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {vs : ℕ → (Fin n → ℝ) → ℝ} {v : (Fin n → ℝ) → ℝ}
    {Gs : ℕ → (Fin n → ℝ) → Fin n → ℝ} {G : (Fin n → ℝ) → Fin n → ℝ}
    (hv : Tendsto (fun j => eLpNorm (vs j - v) 1 μ) atTop (𝓝 0))
    (hG : Tendsto (fun j => eLpNorm (fun x => len (Gs j x - G x)) 1 μ) atTop (𝓝 0))
    (hGm : ∀ j, AEStronglyMeasurable (Gs j - G) μ) (H : ℝ) (hz : ∀ᵐ x ∂μ, |v x| = H → G x = 0) :
    ∃ σ : ℕ → ℕ, ∀ᵐ x ∂μ, Tendsto (fun j => if |vs (σ j) x| < H then Gs (σ j) x else 0)
      atTop (𝓝 (if |v x| < H then G x else 0)) := by
  classical
  have hG' : Tendsto (fun j => eLpNorm (Gs j - G) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG
      (fun _ => zero_le) fun j => eLpNorm_mono_ae_real (hGm j)
        (Eventually.of_forall fun x => norm_le_len (Gs j x - G x))
  obtain ⟨σ, hσ, hvσ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hv).exists_seq_tendsto_ae
  obtain ⟨τ, hτ, hGτ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (hG'.comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨σ ∘ τ, ?_⟩
  filter_upwards [hvσ, hGτ, hz] with x hx hy hz
  have hx' := (hx.comp hτ.tendsto_atTop).abs
  rcases lt_trichotomy |v x| H with h | h | h
  · rw [ite_eq_left h]
    refine hy.congr' ?_
    filter_upwards [hx'.eventually (Iio_mem_nhds h)] with j hj
    exact (ite_eq_left (show |vs (σ (τ j)) x| < H from hj)).symm
  · rw [ite_eq_right h.not_lt]
    have hy0 : Tendsto (fun j => Gs (σ (τ j)) x) atTop (𝓝 0) := hz h ▸ hy
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_zero_iff_norm_tendsto_zero.mp hy0) (fun _ => norm_nonneg _) (fun j => ?_)
    split_ifs <;> simp
  · rw [ite_eq_right h.not_gt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx'.eventually (Ioi_mem_nhds h)] with j hj
    exact (ite_eq_right (not_lt_of_ge (show H < |vs (σ (τ j)) x| from hj).le)).symm

private theorem integral_bound_of_l1_limit {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {Fj : ℕ → α → E} {F : α → E}
    (hj : ∀ j, MemLp (Fj j) 1 μ) (hF : MemLp F 1 μ)
    (hconv : Tendsto (fun j => eLpNorm (Fj j - F) 1 μ) atTop (𝓝 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∫ x, ‖Fj j x‖ ∂μ ≤ B := by
  have hlim : Tendsto (fun j => (eLpNorm (Fj j - F) 1 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hconv
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  let C := ENNReal.ofReal B + eLpNorm F 1 μ
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hF.eLpNorm_ne_top⟩
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun j => ?_⟩
  have hnorm : eLpNorm (Fj j) 1 μ ≤ C := calc
    _ ≤ eLpNorm (Fj j - F) 1 μ + eLpNorm F 1 μ := by
      simpa only [sub_add_cancel] using eLpNorm_add_le (f := Fj j - F) (g := F) (μ := μ) le_rfl
    _ ≤ C := add_le_add_left (by
      rw [← ENNReal.ofReal_toReal ((hj j).sub hF).eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal (hB ⟨j, rfl⟩)) _
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hC, ofReal_integral_eq_lintegral_ofReal
    ((memLp_one_iff_integrable.mp (hj j)).norm) (Eventually.of_forall fun x => norm_nonneg _)]
  rw [eLpNorm_one_eq_lintegral_eNorm (hj j).aestronglyMeasurable] at hnorm
  simpa only [ofReal_norm] using hnorm

private theorem cutoff_test_energy {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 2 < p) (hpn : p < n) {b : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {ν Λ : ℝ} (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b)
    {I : ℕ} {hI : 1 ≤ I} {mSeq : Fin I → ℕ → Radon.LocalSigned Q}
    {vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ}
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq)
    (i : Fin I) (j : ℕ) (hpos : (mSeq i j).neg = 0)
    {G : (Fin n → ℝ) → Fin n → ℝ} (hG : MemSobolevLoc Q p (by linarith) (vSeq i j) G)
    {ψ ζ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψQ : tsupport ψ ⊆ (Q : Set (Fin n → ℝ))) (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hζ : Continuous ζ) (hζc : HasCompactSupport ζ) (hζQ : tsupport ζ ⊆ (Q : Set (Fin n → ℝ)))
    (hζ01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hζone : ∀ x ∈ tsupport ψ, ζ x = 1)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKQ : K ⊆ (Q : Set (Fin n → ℝ)))
    (hψone : ∀ x ∈ K, ψ x = 1)
    (H : ℝ) (hH : 0 < H)
    (hF : IntegrableOn (fun x => dot (b x (G x)) (fun l => fderiv ℝ ψ x (Pi.single l 1))) Q) :
    let GH x := if |vSeq i j x| < H then G x else 0
    ν * (∫ x in K, len (GH x) ^ p) ≤ H *
      ((mSeq i j).pos.real (Subtype.val ⁻¹' tsupport ζ) +
        ∫ x in (Q : Set (Fin n → ℝ)), |dot (b x (G x)) (fun l => fderiv ℝ ψ x (Pi.single l 1))|)
            := by
  classical
  intro GH
  let T x := trunc H hH (vSeq i j x)
  let Dψ (x : Fin n → ℝ) (l : Fin n) := fderiv ℝ ψ x (Pi.single l 1)
  let F x := dot (b x (G x)) (Dψ x)
  let μ := volume.restrict (Q : Set (Fin n → ℝ))
  have hp1 : 1 ≤ p := by linarith
  let : Fact (1 ≤ p) := ⟨hp1⟩
  let : IsLocallyFiniteMeasure (mSeq i j).pos := (mSeq i j).pos_lf
  have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hp0 : 0 < p := by linarith
  have hT : MemSobolevLoc Q p hp1 T GH := trunc_locJet hp1 H hH hG
  have hTB x : |T x| ≤ H := abs_trunc_le_height H hH _
  obtain ⟨hTest, hTestTop⟩ := bounded_truncation_test hp1 hT hTB hψ hψc hψQ
  let t x := T x * ψ x
  have htB x : |t x| ≤ H := by
    rw [show t x = T x * ψ x from rfl, abs_mul, abs_of_nonneg (hψ01 x).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hψ01 x).2).trans (hTB x)
  have ht0 x (hx : x ∉ tsupport ψ) : t x = 0 := by
    dsimp [t]
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  obtain ⟨w, hw, -⟩ := Testing.KT3_exists_elem hTest
  have hw0 := mem_zeroTraceSubspace_of_isCompact w hψc hψQ (by
    filter_upwards [hw] with x hx hx0
    exact hx.trans (ht0 x hx0))
  obtain ⟨f, hfqc, hf⟩ := exists_quasiContinuous_zeroTrace_rep hn (by linarith : 1 < p) Q w hw0
  -- Clamp the test representative and localize its support for integration against the datum.
  let fH x := trunc H hH (f x) * ζ x
  have hfHqc : IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fH :=
    DMOP.DP1_qc_mono (Testing.KT3_isQuasiContinuousOn_mul (continuous_trunc H hH) hζ hζQ hfqc)
      (subset_univ _)
  have hfHeq : fH =ᵐ[μ] t := by
    filter_upwards [hf.trans hw] with x hx
    have hc : trunc H hH (t x) = t x := by
      have hh := abs_le.mp (htB x)
      exact (congrArg (max (-H)) (min_eq_left hh.2)).trans (max_eq_right hh.1)
    change trunc H hH (f x) * ζ x = t x
    rw [hx, hc]
    by_cases h : x ∈ tsupport ψ
    · rw [hζone x h, mul_one]
    · rw [ht0 x h, zero_mul]
  obtain ⟨hTestI, hfHi, -, hTestEq⟩ := (eq_L_eq2 Q p hp hpn b I hI mSeq vSeq hL i j G hG).1
    _ _ hTest hTestTop ⟨tsupport ψ, hψc, hψQ, Eventually.of_forall ht0⟩ _ hfHqc hfHeq
  rw [hpos, integral_zero_measure, sub_zero] at hTestEq
  let L : Set Q := Subtype.val ⁻¹' tsupport ζ
  have hLm : MeasurableSet L := (isClosed_tsupport ζ).measurableSet.preimage measurable_subtype_coe
  have hLc : IsCompact L := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset
      (fun x hx => ⟨⟨x, hζQ hx⟩, rfl⟩)]
    exact hζc
  have hmass : ∫ x : Q, fH x ∂(mSeq i j).pos ≤ H * (mSeq i j).pos.real L := by
    have hi : Integrable (L.indicator (fun _ : Q => H)) (mSeq i j).pos :=
      (integrable_indicator_iff hLm).mpr (integrableOn_const hLc.measure_lt_top.ne)
    calc
      _ ≤ ∫ x : Q, L.indicator (fun _ : Q => H) x ∂(mSeq i j).pos :=
        integral_mono hfHi hi fun x => by
          by_cases hx : x ∈ L
          · rw [indicator_of_mem hx]
            have hB := abs_trunc_le_height H hH (f x)
            change trunc H hH (f x) * ζ x ≤ H
            calc trunc H hH (f x) * ζ x ≤ |trunc H hH (f x)| * ζ x :=
                   mul_le_mul_of_nonneg_right (le_abs_self _) (hζ01 x).1
              _ ≤ |trunc H hH (f x)| := mul_le_of_le_one_right (abs_nonneg _) (hζ01 x).2
              _ ≤ H := hB
          · rw [indicator_of_notMem hx]
            change trunc H hH (f x) * ζ x ≤ 0
            rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      _ = H * (mSeq i j).pos.real L := by rw [integral_indicator hLm, setIntegral_const,
          smul_eq_mul, mul_comm]
  let e x := ψ x * len (GH x) ^ p
  have hei : Integrable e μ := by
    have heK := (integrable_length_power hp0 hT.2.1 hψc hψQ).mul_continuousOn
      hψ.continuous.continuousOn hψc.isCompact
    have heI : IntegrableOn e (tsupport ψ) := by simpa only [e, mul_comm] using heK
    refine heI.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => ?_
    simp only [e, image_eq_zero_of_notMem_tsupport hx.2, zero_mul]
  have hKenergy : ∫ x in K, len (GH x) ^ p ≤ ∫ x, e x ∂μ := by
    rw [show (∫ x in K, len (GH x) ^ p) = ∫ x in K, e x from
      setIntegral_congr_fun hK.measurableSet fun x hx => by dsimp [e]; rw [hψone x hx, one_mul]]
    exact setIntegral_mono_set hei (Eventually.of_forall fun x =>
      mul_nonneg (hψ01 x).1 (Real.rpow_nonneg (len_nonneg _) _)) (Eventually.of_forall hKQ)
  have hco := (fieldlem Q p hp hpn ν Λ b hb).1
  have hbound : ν * (∫ x, e x ∂μ) ≤
      (∫ x, dot (b x (G x)) (T x • Dψ x + ψ x • GH x) ∂μ) + H * ∫ x, |F x| ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hTestI (hF.abs.const_mul H)]
    refine integral_mono_ae (hei.const_mul ν) (hTestI.add (hF.abs.const_mul H)) ?_
    filter_upwards [hco] with x hx
    rw [dot_add_right, dot_smul, dot_smul]
    have hh : ν * len (GH x) ^ p ≤ dot (b x (G x)) (GH x) := by
      by_cases h : |vSeq i j x| < H
      · simpa only [GH, h, ↓reduceIte] using hx.2 (G x)
      · simp [GH, h, dot_zero, len_zero, Real.zero_rpow hp0.ne']
    have hh' := mul_le_mul_of_nonneg_left hh (hψ01 x).1
    have hcross : 0 ≤ T x * F x + H * |F x| := by
      have he := (neg_abs_le (T x * F x))
      rw [abs_mul] at he
      linarith [mul_le_mul_of_nonneg_right (hTB x) (abs_nonneg (F x))]
    change ν * (ψ x * len (GH x) ^ p) ≤ T x * F x + ψ x * dot (b x (G x)) (GH x) + H * |F x|
    linarith [mul_left_comm ν (ψ x) (len (GH x) ^ p)]
  calc
    _ ≤ ν * ∫ x, e x ∂μ := mul_le_mul_of_nonneg_left hKenergy hb.2.1.le
    _ ≤ _ := hbound
    _ ≤ H * ((mSeq i j).pos.real L + ∫ x, |F x| ∂μ) := by
      rw [hTestEq]
      linarith [hmass, mul_add H ((mSeq i j).pos.real L) (∫ x, |F x| ∂μ)]

/-- `lem:super#linear-energy`: under (L) with `m_{i,j} ≥ 0`, for every compact
`K ⊂ Q` one constant `C_K` bounds `∫_K |DT_H(v_j)|^p` and `∫_K |DT_H(v)|^p` by `C_K H` for all `j`
and `H > 0`. -/
theorem lem_super.linear_energy {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ)
    (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq)
    (hnonneg : ∀ i j, (mSeq i j).neg = 0)
    (i : Fin I) (v : (Fin n → ℝ) → ℝ) (Dv : (Fin n → ℝ) → (Fin n → ℝ))
    (hv : IsLocalFluxLimit Q p hp hpn (vSeq i) v Dv) :
    ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) → ∃ CK : ℝ,
      (∀ (j : ℕ) (H : ℝ) (hH : 0 < H) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolevLoc Q 1 le_rfl (fun x => trunc H hH (vSeq i j x)) G →
        IntegrableOn (fun x => len (G x) ^ p) K ∧ ∫ x in K, len (G x) ^ p ≤ CK * H) ∧
      ∀ (H : ℝ) (hH : 0 < H) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolevLoc Q 1 le_rfl (fun x => trunc H hH (v x)) G →
        IntegrableOn (fun x => len (G x) ^ p) K ∧ ∫ x in K, len (G x) ^ p ≤ CK * H := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let : Fact (1 ≤ p) := ⟨hp1⟩
  have hdata := hL
  obtain ⟨⟨ν, Λ, hb⟩, G₁, hG₁, hL1, ⟨m, hm⟩, -⟩ := hdata
  obtain ⟨G, hG, hconv, -⟩ := hv
  have hs : 1 < sStar n p hp hpn := by linarith [(sStar_spec n p hp hpn).1]
  obtain ⟨hv1, hconv1⟩ := hconv 1 le_rfl hs
  have hs' : 1 ≤ p - 1 := by linarith
  obtain ⟨hvS, hconvS⟩ := hconv (p - 1) hs' (sStar_spec n p hp hpn).1
  let Gcut (j : ℕ) (H : ℝ) (x : Fin n → ℝ) := if |vSeq i j x| < H then G j x else 0
  let Vcut (H : ℝ) (x : Fin n → ℝ) := if |v x| < H then Dv x else 0
  have hGcut j H hH : MemSobolevLoc Q p hp1 (fun x => trunc H hH (vSeq i j x)) (Gcut j H) :=
    trunc_locJet hp1 H hH (hG j)
  have hVcut H hH : MemSobolevLoc Q 1 le_rfl (fun x => trunc H hH (v x)) (Vcut H) :=
    trunc_locJet le_rfl H hH hv1
  have happrox (K : Set (Fin n → ℝ)) (hK : IsCompact K) (hKQ : K ⊆ (Q : Set (Fin n → ℝ))) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (H : ℝ), 0 < H →
        IntegrableOn (fun x => len (Gcut j H x) ^ p) K ∧
        ∫ x in K, len (Gcut j H x) ^ p ≤ C * H := by
    obtain ⟨ψ, hψ, hψc, hψQ, hψ01, U, -, hKU, -, hψone⟩ :=
      exists_smooth_cutoff_eq_one Q.isOpen hK hKQ
    obtain ⟨ζ, hζ, hζc, hζQ, hζ01, W, -, hψW, -, hζone⟩ :=
      exists_smooth_cutoff_eq_one Q.isOpen hψc hψQ
    let L : Set Q := Subtype.val ⁻¹' tsupport ζ
    have hLc : IsCompact L := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset
        (fun x hx => ⟨⟨x, hζQ hx⟩, rfl⟩)]
      exact hζc
    -- A single nonnegative vague test bounds every mass on the compact cutoff support.
    obtain ⟨η, hηL, -, hη01⟩ := Radon.R5_exists_cutoff hLc isOpen_univ (subset_univ L)
    have hηconv := hm i η
    simp only [hnonneg, integral_zero_measure, sub_zero] at hηconv
    obtain ⟨B, hB⟩ := hηconv.bddAbove_range
    let Bm := max B 0
    have hBm0 : 0 ≤ Bm := le_max_right _ _
    have hBm j : (mSeq i j).pos.real L ≤ Bm := by
      let : IsLocallyFiniteMeasure (mSeq i j).pos := (mSeq i j).pos_lf
      apply ENNReal.toReal_le_of_le_ofReal hBm0
      exact (Radon.R5_measure_le_integral (mSeq i j).pos η hηL (fun x => (hη01 x).1)).trans
        (ENNReal.ofReal_le_ofReal ((hB ⟨j, rfl⟩).trans (le_max_left _ _)))
    obtain ⟨D, hψD, hDc, hDQ⟩ := exists_open_between_compact_and_open hψc hψQ
    let μD := volume.restrict (D : Set (Fin n → ℝ))
    let : IsFiniteMeasure μD := isFiniteMeasure_restrict.2
      ((measure_mono subset_closure).trans_lt hDc.measure_lt_top).ne
    let E := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
    have hmem j : MemLp (fun x => E (G j x)) (ENNReal.ofReal (p - 1)) μD :=
      E.comp_memLp' (((hG j).2.1 D hDc hDQ).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith)))
    have hDvE := E.comp_memLp' (hvS.2.1 D hDc hDQ)
    have ht : Tendsto (fun j => eLpNorm ((fun x => E (G j x)) - (fun x => E (Dv x)))
        (ENNReal.ofReal (p - 1)) μD) atTop (𝓝 0) :=
      (hconvS D hDc hDQ).2.congr fun j => eLpNorm_congr_norm_ae
        (continuous_len.comp_aestronglyMeasurable
          (((hG j).2.1 D hDc hDQ).aestronglyMeasurable.sub (hvS.2.1 D hDc
              hDQ).aestronglyMeasurable))
        ((hmem j).sub hDvE).aestronglyMeasurable (Eventually.of_forall fun x => by
          change ‖len (G j x - Dv x)‖ = ‖E (G j x) - E (Dv x)‖
          rw [← map_sub, norm_len]
          exact (norm_symm_eq_len _).symm)
    obtain ⟨hBj, hBv, hT⟩ := fieldlem.flux_continuity p hp hpn Q b ⟨ν, Λ, hb⟩ (p - 1)
      le_rfl D (subset_closure.trans hDQ) D.isOpen.measurableSet.nullMeasurableSet G Dv
      hmem hDvE ht
    have hquot : (p - 1) / (p - 1) = 1 := div_self (by linarith)
    simp only [hquot, ENNReal.ofReal_one] at hBj hBv hT
    obtain ⟨BF, hBF0, hBF⟩ := integral_bound_of_l1_limit hBj hBv hT
    let Dψ (x : Fin n → ℝ) (l : Fin n) := fderiv ℝ ψ x (Pi.single l 1)
    have hDψc : Continuous Dψ :=
      continuous_pi fun l => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDψ0 (x : Fin n → ℝ) (hx : x ∉ tsupport ψ) : Dψ x = 0 := by
      funext l
      simp [Dψ, fderiv_of_notMem_tsupport ℝ hx]
    have hDψs : HasCompactSupport (fun x => len (Dψ x)) :=
      HasCompactSupport.intro hψc fun x hx => by rw [hDψ0 x hx, len_zero]
    obtain ⟨M, hM⟩ := (continuous_len.comp hDψc).bounded_above_of_compact_support hDψs
    have hMle x : len (Dψ x) ≤ M := by simpa only [Function.comp_apply, norm_len] using hM x
    have hM0 : 0 ≤ M := (len_nonneg _).trans (hMle 0)
    have hFF j : IntegrableOn (fun x => dot (b x (G j x)) (Dψ x)) Q :=
      ((hL1 i j).2 ψ ⟨hψ, hψc, hψQ⟩).1.congr (by
        filter_upwards [weakGradient_ae_eq_of_memLpLoc (hG₁ i j) (hG j)] with x hx
        rw [ofLp_smoothGradient, hx])
    have hFFB j : (∫ x in (Q : Set (Fin n → ℝ)), |dot (b x (G j x)) (Dψ x)|) ≤ M * BF := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet
        (subset_closure.trans hDQ) (fun x hx => by
          rw [hDψ0 x (fun h => hx.2 (hψD h)), dot_zero, abs_zero])]
      have hi := (memLp_one_iff_integrable.mp (hBj j)).norm
      calc
        _ ≤ ∫ x, M * ‖E (b x (G j x))‖ ∂μD := by
          refine integral_mono ((hFF j).abs.mono_measure
            (Measure.restrict_mono (subset_closure.trans hDQ) le_rfl)) (hi.const_mul M) fun x => ?_
          rw [mul_comm M, show ‖E (b x (G j x))‖ = len (b x (G j x)) from norm_symm_eq_len _]
          exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (hMle x) (len_nonneg _))
        _ ≤ M * BF := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hBF j) hM0
    let C := (Bm + M * BF) / ν
    refine ⟨C, div_nonneg (add_nonneg hBm0 (mul_nonneg hM0 hBF0)) hb.2.1.le, fun j H hH => ?_⟩
    refine ⟨integrable_length_power hp0 (hGcut j H hH).2.1 hK hKQ, ?_⟩
    have he := cutoff_test_energy hp hpn hb hL i j (hnonneg i j) (hG j)
      hψ hψc hψQ hψ01 hζ.continuous hζc hζQ hζ01 (fun x hx => hζone x (hψW hx))
      hK hKQ (fun x hx => hψone x (hKU hx)) H hH (hFF j)
    change ν * (∫ x in K, len (Gcut j H x) ^ p) ≤ H *
      ((mSeq i j).pos.real L + ∫ x in (Q : Set (Fin n → ℝ)), |dot (b x (G j x)) (Dψ x)|) at he
    have he' := he.trans (mul_le_mul_of_nonneg_left (add_le_add (hBm j) (hFFB j)) hH.le)
    calc
      _ ≤ H * (Bm + M * BF) / ν := (le_div_iff₀ hb.2.1).mpr (by
        rw [mul_comm _ ν]
        exact he')
      _ = C * H := by dsimp [C]; ring
  have hlimit (K : Set (Fin n → ℝ)) (hK : IsCompact K) (hKQ : K ⊆ (Q : Set (Fin n → ℝ)))
      (C : ℝ) (hC0 : 0 ≤ C)
      (hC : ∀ (j : ℕ) (H : ℝ), 0 < H →
        IntegrableOn (fun x => len (Gcut j H x) ^ p) K ∧
        ∫ x in K, len (Gcut j H x) ^ p ≤ C * H)
      (H : ℝ) (hH : 0 < H) :
      IntegrableOn (fun x => len (Vcut H x) ^ p) K ∧ ∫ x in K, len (Vcut H x) ^ p ≤ C * H := by
    obtain ⟨D, hKD, hDc, hDQ⟩ := exists_open_between_compact_and_open hK hKQ
    have ht := hconv1 D hDc hDQ
    have hzero : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), |v x| = H → Dv x = 0 := by
      have ha := grad_zero_on_null_preimage le_rfl hv1 (Z := {H}) Real.volume_singleton
      have hb := grad_zero_on_null_preimage le_rfl hv1 (Z := {-H}) Real.volume_singleton
      filter_upwards [ha, hb] with x hx hy he
      rcases abs_cases (v x) with ⟨he', -⟩ | ⟨he', -⟩
      · exact hx (mem_singleton_iff.mpr (he'.symm.trans he))
      · exact hy (mem_singleton_iff.mpr (by linarith))
    obtain ⟨σ, hσ⟩ := truncate_gradient_ae_limit (by simpa using ht.1) (by simpa using ht.2)
      (fun j => ((hG j).2.1 D hDc hDQ).aestronglyMeasurable.sub (hv1.2.1 D hDc
          hDQ).aestronglyMeasurable) H
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hDQ) hzero)
    let e j x := ENNReal.ofReal (len (Gcut (σ j) H x) ^ p)
    let e₀ x := ENNReal.ofReal (len (Vcut H x) ^ p)
    have hE : Continuous (fun z : Fin n → ℝ => len z ^ p) :=
      continuous_len.rpow_const (fun _ => Or.inr hp0.le)
    have hlim : ∀ᵐ x ∂volume.restrict K, Tendsto (fun j => e j x) atTop (𝓝 (e₀ x)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hKD hσ] with x hx
      exact ((ENNReal.continuous_ofReal.comp hE).tendsto _).comp hx
    have hjm j : AEMeasurable (e j) (volume.restrict K) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hC (σ j) H
          hH).1.aestronglyMeasurable.aemeasurable
    -- The level sets at both endpoints have zero weak gradient, so Fatou applies at the same
    -- height.
    have hbound0 : ∫⁻ x in K, e₀ x ≤ ENNReal.ofReal (C * H) := calc
      _ = ∫⁻ x in K, atTop.liminf (fun j => e j x) :=
        lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
      _ ≤ atTop.liminf (fun j => ∫⁻ x in K, e j x) := lintegral_liminf_le' hjm
      _ ≤ ENNReal.ofReal (C * H) := liminf_le_of_frequently_le'
        (Frequently.of_forall fun j => by
          rw [show (∫⁻ x in K, e j x) = ENNReal.ofReal (∫ x in K, len (Gcut (σ j) H x) ^ p) from
            (ofReal_integral_eq_lintegral_ofReal (hC (σ j) H hH).1
              (Eventually.of_forall fun x => Real.rpow_nonneg (len_nonneg _) _)).symm]
          exact ENNReal.ofReal_le_ofReal (hC (σ j) H hH).2)
    have he₀nn : ∀ᵐ x ∂volume.restrict K, 0 ≤ len (Vcut H x) ^ p :=
      Eventually.of_forall fun x => Real.rpow_nonneg (len_nonneg _) _
    have hI : IntegrableOn (fun x => len (Vcut H x) ^ p) K := by
      refine ⟨hE.comp_aestronglyMeasurable (memLp_of_isCompact (hVcut H hH).2.1 hK
          hKQ).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal he₀nn).mpr (hbound0.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hI, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 hH.le)).mp ?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal hI he₀nn]
    exact hbound0
  have hjet (H : ℝ) (hH : 0 < H) :
      MemSobolevLoc Q p hp1 (fun x => trunc H hH (v x)) (Vcut H) := by
    have hj := hVcut H hH
    refine ⟨fun V hVc hVQ => ?_, fun V hVc hVQ => ?_, hj.2.2⟩
    · let : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
        isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
      exact MemLp.of_bound (hj.1 V hVc hVQ).aestronglyMeasurable H
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using
            abs_trunc_le_height H hH (v x))
    · obtain ⟨C, hC0, hC⟩ := happrox _ hVc hVQ
      have hi := (hlimit _ hVc hVQ C hC0 hC H hH).1.mono_set subset_closure
      have h := integrable_norm_rpow_iff (hj.2.1 V hVc hVQ).aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      apply h.mp
      rw [ENNReal.toReal_ofReal hp0.le]
      exact hi.mono' (((hj.2.1 V hVc hVQ).aestronglyMeasurable.norm.aemeasurable.pow_const
          p).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_len _) hp0.le)
  intro K hK hKQ
  obtain ⟨C, hC0, hC⟩ := happrox K hK hKQ
  refine ⟨C, ?_, ?_⟩
  · intro j H hH G' hG'
    have hEq : Gcut j H =ᵐ[volume.restrict K] G' := ae_restrict_of_ae_restrict_of_subset hKQ
      (weakGradient_ae_eq_of_memLpLoc (hGcut j H hH) hG')
    have hPow : (fun x => len (Gcut j H x) ^ p) =ᵐ[volume.restrict K] (fun x => len (G' x) ^ p) :=
      hEq.mono fun x hx => by simp only [hx]
    exact ⟨(hC j H hH).1.congr hPow, (integral_congr_ae hPow.symm).trans_le (hC j H hH).2⟩
  · intro H hH G' hG'
    have hh := hlimit K hK hKQ C hC0 hC H hH
    have hEq : Vcut H =ᵐ[volume.restrict K] G' :=
      ae_restrict_of_ae_restrict_of_subset hKQ (weakGradient_ae_eq_of_memLpLoc (hjet H hH) hG')
    have hPow : (fun x => len (Vcut H x) ^ p) =ᵐ[volume.restrict K] (fun x => len (G' x) ^ p) :=
      hEq.mono fun x hx => by simp only [hx]
    exact ⟨hh.1.congr hPow, (integral_congr_ae hPow.symm).trans_le hh.2⟩

end PLaplace.Paper

end
