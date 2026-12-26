/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Super.FullRepresentative
public import LeanPool.SolaUnique.Paper.Flux.L1
public import LeanPool.SolaUnique.Paper.Ratio.UVS
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Paper.Prelim.Potential.Riesz
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.Potential.FluxMeasure
import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Ext

/-! # Super: Step3 -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ContDiff CompactlySupported

namespace PLaplace.Paper

private theorem local_flux_convergence {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 2 < p} {hpn : p < n} {b : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hb : IsCenteredField Q p hp hpn b)
    {vs : ℕ → (Fin n → ℝ) → ℝ} {v : (Fin n → ℝ) → ℝ} {Dv : (Fin n → ℝ) → Fin n → ℝ}
    (hv : IsLocalFluxLimit Q p hp hpn vs v Dv)
    {G : ℕ → (Fin n → ℝ) → Fin n → ℝ}
    (hG : ∀ j, MemSobolevLoc Q p (by linarith) (vs j) (G j))
    (V : TopologicalSpace.Opens (Fin n → ℝ)) (hVc : IsCompact (closure (V : Set (Fin n → ℝ))))
    (hVQ : closure (V : Set (Fin n → ℝ)) ⊆ Q) :
    let μ := volume.restrict (V : Set (Fin n → ℝ))
    (∀ j, MemLp (fun x => b x (G j x)) 1 μ) ∧ MemLp (fun x => b x (Dv x)) 1 μ ∧
      Tendsto (fun j => eLpNorm (fun x => b x (G j x) - b x (Dv x)) 1 μ) atTop (𝓝 0) := by
  intro μ
  have hs : 1 ≤ p - 1 := by linarith
  obtain ⟨G', hG', hconv, -⟩ := hv
  obtain ⟨hDv, hconv⟩ := hconv (p - 1) hs (sStar_spec n p hp hpn).1
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  let E := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have hD (j : ℕ) : G' j =ᵐ[μ] G j :=
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ)
      (weakGradient_ae_eq_of_memLpLoc (hG' j) (hG j))
  have hmem j : MemLp (fun x => E (G' j x)) (ENNReal.ofReal (p - 1)) μ :=
    E.comp_memLp' (((hG' j).2.1 V hVc hVQ).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith)))
  have hDvE := E.comp_memLp' (hDv.2.1 V hVc hVQ)
  have ht : Tendsto (fun j => eLpNorm ((fun x => E (G' j x)) - (fun x => E (Dv x)))
      (ENNReal.ofReal (p - 1)) μ) atTop (𝓝 0) :=
    (hconv V hVc hVQ).2.congr fun j => eLpNorm_congr_norm_ae
      (continuous_len.comp_aestronglyMeasurable
        (((hG' j).2.1 V hVc hVQ).aestronglyMeasurable.sub (hDv.2.1 V hVc hVQ).aestronglyMeasurable))
      ((hmem j).sub hDvE).aestronglyMeasurable (Eventually.of_forall fun x => by
        change ‖len (G' j x - Dv x)‖ = ‖E (G' j x) - E (Dv x)‖
        rw [← map_sub, norm_len]
        exact (norm_symm_eq_len _).symm)
  obtain ⟨hBj, hB, hT⟩ := fieldlem.flux_continuity p hp hpn Q b hb (p - 1) le_rfl V
    (subset_closure.trans hVQ) V.isOpen.measurableSet.nullMeasurableSet G' Dv
    hmem hDvE ht
  have hquot : (p - 1) / (p - 1) = 1 := div_self (by linarith)
  simp only [hquot, ENNReal.ofReal_one] at hBj hB hT
  let E' := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hBj' j : MemLp (fun x => b x (G' j x)) 1 μ := E'.comp_memLp' (hBj j)
  refine ⟨fun j => (hBj' j).ae_eq ((hD j).mono fun x hx => by rw [hx]),
    E'.comp_memLp' hB, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
    (fun _ => zero_le) fun j => ?_
  have he : (fun x => b x (G j x) - b x (Dv x)) =ᵐ[μ]
      fun x => b x (G' j x) - b x (Dv x) := (hD j).symm.mono fun x hx => by simp only [hx]
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_mono_eNorm ((hBj' j).sub (E'.comp_memLp' hB)).aestronglyMeasurable fun x => by
    change ‖b x (G' j x) - b x (Dv x)‖ₑ ≤ ‖E (b x (G' j x)) - E (b x (Dv x))‖ₑ
    rw [← map_sub, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_le_len _).trans_eq (norm_symm_eq_len _).symm)

private theorem flux_pairing_limit {n : ℕ} {Q V : TopologicalSpace.Opens (Fin n → ℝ)}
    (hVQ : (V : Set (Fin n → ℝ)) ⊆ Q)
    {Fj : ℕ → (Fin n → ℝ) → Fin n → ℝ} {F : (Fin n → ℝ) → Fin n → ℝ}
    (hFj : ∀ j, MemLp (Fj j) 1 (volume.restrict (V : Set (Fin n → ℝ))))
    (hF : MemLp F 1 (volume.restrict (V : Set (Fin n → ℝ))))
    (hFconv : Tendsto (fun j => eLpNorm (fun x => Fj j x - F x) 1
      (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0))
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφV : tsupport φ ⊆ (V : Set (Fin n → ℝ))) :
    let Dφ x l := fderiv ℝ φ x (Pi.single l 1)
    Tendsto (fun j => ∫ x in (Q : Set (Fin n → ℝ)), dot (Fj j x) (Dφ x)) atTop
      (𝓝 (∫ x in (Q : Set (Fin n → ℝ)), dot (F x) (Dφ x))) := by
  intro Dφ
  let μ := volume.restrict (V : Set (Fin n → ℝ))
  have hψ : MemLp Dφ ⊤ μ :=
    ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp'
      ((continuous_smoothGradient hφ).memLp_of_hasCompactSupport (μ := volume)
        (hasCompactSupport_smoothGradient hφc))).restrict _
  have hEq (B : (Fin n → ℝ) → Fin n → ℝ) :
      ∫ x in (Q : Set (Fin n → ℝ)), dot (B x) (Dφ x) = ∫ x, dot (B x) (Dφ x) ∂μ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hVQ (fun x hx
        => ?_)
    have hxφ : x ∉ tsupport φ := fun h => hx.2 (hφV h)
    simp [Dφ, fderiv_of_notMem_tsupport ℝ hxφ, dot]
  simp_rw [hEq]
  let g x := dot (F x) (Dφ x)
  let gj j x := dot (Fj j x) (Dφ x)
  have hg := integrable_dot hF hψ
  have hgj j := integrable_dot (hFj j) hψ
  refine tendsto_integral_of_L1 g hg.aestronglyMeasurable (Eventually.of_forall hgj) ?_
  have hbound j : (∫⁻ x, ‖gj j x - g x‖ₑ ∂μ) ≤
      ((n : ℝ≥0) : ℝ≥0∞) * eLpNorm (fun x => Fj j x - F x) 1 μ * eLpNorm Dφ ⊤ μ := by
    have hdiff x : gj j x - g x = dot (Fj j x - F x) (Dφ x) :=
      (dot_sub_left _ _ _).symm
    simp_rw [hdiff]
    exact lintegral_eNorm_le_eLpNorm_one.trans
      (eLpNorm_dot_le (p := 1) (q := ⊤) ((hFj j).sub hF).aestronglyMeasurable
          hψ.aestronglyMeasurable)
  have ht := ENNReal.Tendsto.mul_const
    (b := eLpNorm Dφ ⊤ μ)
    (ENNReal.Tendsto.const_mul (a := ((n : ℝ≥0) : ℝ≥0∞)) hFconv (Or.inr ENNReal.coe_ne_top))
    (Or.inr hψ.eLpNorm_ne_top)
  simp only [mul_zero, zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hbound

/-- `lem:super#step3`: the limiting smooth equation identifies
the Riesz measure of the superharmonic representative, which agrees quasi everywhere
with the finite full truncation representative. -/
theorem lem_super.step3 {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (I : ℕ)
    (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq)
    (m : Radon.LocalSigned Q)
    (hm : ∀ (i : Fin I) (φ : C_c(Q, ℝ)),
      Tendsto (fun j => (∫ x, φ x ∂(mSeq i j).pos) - ∫ x, φ x ∂(mSeq i j).neg)
        atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg)))
    (i : Fin I) (v : (Fin n → ℝ) → ℝ) (Dv : (Fin n → ℝ) → Fin n → ℝ)
    (hv : IsLocalFluxLimit Q p hp hpn (vSeq i) v Dv)
    (u : (Fin n → ℝ) → EReal) (hu : IsSuperharmonic Q p hp hpn b hL.1 u)
    (huv : u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => (v x : EReal)))
    (hcap : ∀ k : ℝ, 0 < k → IsLocalWeakSolution Q p hp hpn b hL.1 (fun x => min (v x) k) .gt)
    (hlower : ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) →
      ∃ C : ℝ, ∀ᵐ x ∂volume.restrict K, -C ≤ v x)
    (henergy : ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) →
      ∃ C : ℝ, ∀ (k : ℝ) (hk : 0 < k) (G : (Fin n → ℝ) → Fin n → ℝ),
        MemSobolevLoc Q 1 le_rfl (fun x => trunc k hk (v x)) G →
        IntegrableOn (fun x => len (G x) ^ p) K ∧ ∫ x in K, len (G x) ^ p ≤ C * k) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    m.neg = 0 ∧ Positive.IsRieszMeasure Q b u m.pos ∧ fieldlem.WeakEquation Q b Dv m.pos m.neg ∧
    (∀ U : (Fin n → ℝ) → EReal,
      (∀ (k : ℝ) (hk : 0 < k) (wt : (Fin n → ℝ) → ℝ),
        IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => trunc k hk (v x)) →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
          (fun x => wt x = (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal)) →
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => U x = u x ∧ U x ≠ ⊤ ∧ U x ≠ ⊥)) := by
  have hp1 : 1 ≤ p := by linarith
  let : Fact (1 ≤ p) := ⟨hp1⟩
  have hdata := hL
  obtain ⟨hb, G, hG, hL1, -, -⟩ := hdata
  have hflux := local_flux_convergence hb hv (hG i)
  have hFlux1 : MemLpLoc Q 1 le_rfl (fun x => b x (Dv x)) :=
    fun V hVc hVQ => by simpa using (hflux V hVc hVQ).2.1
  have hEquation : fieldlem.WeakEquation Q b Dv m.pos m.neg := by
    intro φ hφ hφc hφQ
    refine ⟨integrable_flux hFlux1 hφ hφc hφQ, ?_⟩
    obtain ⟨V, hφV, hVc, hVQ⟩ := exists_open_between_compact_and_open hφc hφQ
    obtain ⟨hFj, hF, ht⟩ := hflux V hVc hVQ
    have hP := flux_pairing_limit (subset_closure.trans hVQ) hFj hF ht hφ hφc hφV
    let ψ : C_c(Q, ℝ) := ⟨⟨fun x => φ x, hφ.continuous.comp continuous_subtype_val⟩,
      hasCompactSupport_comp_val hφc hφQ⟩
    have hvague := hm i ψ
    refine tendsto_nhds_unique hP (hvague.congr fun j => ?_)
    change ((∫ x : Q, φ x ∂(mSeq i j).pos) - ∫ x : Q, φ x ∂(mSeq i j).neg) =
      ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (G i j x)) (WithLp.ofLp (smoothGradient φ x))
    exact (((hL1 i j).2 φ ⟨hφ, hφc, hφQ⟩).2).symm
  have hs : 1 < sStar n p hp hpn := by linarith [(sStar_spec n p hp hpn).1]
  have hvdata := hv
  obtain ⟨Gv, hGv, hv1, -⟩ := hvdata
  have hV := (hv1 1 le_rfl hs).1
  have huReal : (fun x => (u x).toReal) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] v :=
    huv.mono fun x hx => by simp only [hx, EReal.toReal_coe]
  have hUdv : MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) Dv :=
    ⟨fun V hVc hVQ => (hV.1 V hVc hVQ).ae_eq
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ) huReal.symm),
      hV.2.1, hasWeakGradient_congr_ae hV.2.2 huReal.symm EventuallyEq.rfl⟩
  obtain ⟨-, -, -, -, ⟨ν, hν, -⟩, -⟩ := thm_potential.riesz Q p hp hpn b hL.1 u hu
  obtain ⟨hUfin, hνr, hνlf, Du, hDu, -, hνeq⟩ := hν
  have hDuDv := weakGradient_ae_eq_of_memLpLoc hDu hUdv
  let : IsLocallyFiniteMeasure ν := hνlf
  let : IsLocallyFiniteMeasure m.pos := m.pos_lf
  let : IsLocallyFiniteMeasure m.neg := m.neg_lf
  let : IsFiniteMeasureOnCompacts (ν + m.neg) := ⟨fun K hK => by
    rw [add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  have hpos : m.pos = ν + m.neg := by
    refine Positive.measure_ext_of_smoothTests Q m.pos (ν + m.neg) inferInstance inferInstance
      (fun φ hφ hφc hφQ => ?_)
    have hi (ρ : Measure Q) [IsLocallyFiniteMeasure ρ] : Integrable (fun x : Q => φ x) ρ :=
      (hφ.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (hasCompactSupport_comp_val hφc hφQ)
    have h1 := (hEquation φ hφ hφc hφQ).2
    have h2 := hνeq φ hφ hφc hφQ
    have h3 : (∫ x in (Q : Set (Fin n → ℝ)), dot (b x (Du x)) (fun l => fderiv ℝ φ x (Pi.single
        l 1))) =
        ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (Dv x)) (fun l => fderiv ℝ φ x (Pi.single l 1)) :=
      integral_congr_ae (hDuDv.mono fun x hx => by simp only [hx])
    rw [integral_add_measure (hi ν) (hi m.neg)]
    linarith
  have hle : m.neg ≤ m.pos := by
    rw [hpos]
    exact Measure.le_iff'.mpr fun K => by rw [add_apply]; exact le_add_self
  have hneg : m.neg = 0 := (Measure.MutuallySingular.self_iff m.neg).mp
    (m.singular.mono hle le_rfl)
  have hRiesz : Positive.IsRieszMeasure Q b u m.pos := by
    refine ⟨hUfin, inferInstance, m.pos_lf, Dv, hUdv, hFlux1, fun φ hφ hφc hφQ => ?_⟩
    simpa only [hneg, integral_zero_measure, sub_zero] using (hEquation φ hφ hφc hφQ).2
  exact ⟨hneg, hRiesz, hEquation,
    lem_super.full_representative Q p hp hpn b hL.1 v hV.1 u hu huv hcap hlower henergy⟩

end PLaplace.Paper

end
