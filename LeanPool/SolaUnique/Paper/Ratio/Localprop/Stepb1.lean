/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Localprop.Caseb

import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Localprop: Stepb1 -/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace PLaplace.Paper

private theorem signed_ramp_properties (N : ℝ) (hN : 0 < N) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    let h := fun t => σ * ramp N N hN (σ * t)
    (∃ L : ℝ≥0, LipschitzWith L h) ∧ HasCompactSupport (deriv h) ∧
    (∀ t, |h t| ≤ 1) ∧
    (∀ t, σ * t ≠ N → σ * t ≠ N + N →
      deriv h t = if N < σ * t ∧ σ * t < N + N then 1 / N else 0) ∧
    ∃ hInf, Tendsto h atTop (𝓝 hInf) := by
  intro h
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlin : Continuous (fun t : ℝ => σ * t) := continuous_const.mul continuous_id
  obtain ⟨hl, hr, hm⟩ := ramp_spec N N hN
  have hleft (t : ℝ) (ht : σ * t < N) : deriv h t = 0 := by
    refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hlin.continuousAt.eventually (gt_mem_nhds ht)] with y hy
    exact show σ * ramp N N hN (σ * y) = 0 by rw [hl _ hy.le, mul_zero]
  have hright (t : ℝ) (ht : N + N < σ * t) : deriv h t = 0 := by
    refine ((hasDerivAt_const t σ).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hlin.continuousAt.eventually (lt_mem_nhds ht)] with y hy
    exact show σ * ramp N N hN (σ * y) = σ by rw [hr _ hy.le, mul_one]
  have hscale := lipschitzWith_smul (β := ℝ) (N⁻¹ : ℝ)
  have hbase := ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).sub (LipschitzWith.const
      N)).max_const 0
  have hRamp : LipschitzWith (‖(N⁻¹ : ℝ)‖₊ * (1 + 0)) (ramp N N hN) := by
    unfold ramp
    simpa only [Function.comp_def, id_eq, smul_eq_mul, div_eq_mul_inv, mul_comm N⁻¹]
      using (hscale.comp hbase).const_min 1
  have hLip : LipschitzWith (‖σ‖₊ * ((‖(N⁻¹ : ℝ)‖₊ * (1 + 0)) * ‖σ‖₊)) h := by
    exact (lipschitzWith_smul (β := ℝ) σ).comp (hRamp.comp (lipschitzWith_smul (β := ℝ) σ))
  refine ⟨⟨_, hLip⟩, ?_, ?_, ?_, ?_⟩
  · apply (isCompact_Icc (a := -(N + N)) (b := N + N)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_Icc
    intro t ht
    change deriv h t ≠ 0 at ht
    have habs : |t| ≤ N + N := by
      by_contra! hbig
      have hh : N + N < |σ * t| := by simpa [abs_mul, hsabs] using hbig
      rcases lt_abs.mp hh with hlt | hgt
      · exact ht (hright _ hlt)
      · exact ht (hleft _ (by linarith))
    exact abs_le.mp habs
  · intro t
    change |σ * ramp N N hN (σ * t)| ≤ 1
    have hR : 0 ≤ ramp N N hN (σ * t) := by unfold ramp; positivity
    rw [abs_mul, hsabs, one_mul, abs_of_nonneg hR]
    exact min_le_left _ _
  · intro t ht₁ ht₂
    by_cases hlt : σ * t < N
    · rw [hleft _ hlt, ite_eq_right (fun hat => (not_lt_of_ge hlt.le) hat.1)]
    by_cases hgt : N + N < σ * t
    · rw [hright _ hgt, ite_eq_right (fun hat => (not_lt_of_ge hgt.le) hat.2)]
    have hi : N < σ * t ∧ σ * t < N + N :=
      ⟨lt_of_le_of_ne (le_of_not_gt hlt) ht₁.symm, lt_of_le_of_ne (le_of_not_gt hgt) ht₂⟩
    rw [ite_eq_left hi]
    have hD := ((hm _ hi.1 hi.2).comp t ((hasDerivAt_id t).const_mul σ)).const_mul σ
    have hC : σ * (1 / N * (σ * 1)) = 1 / N := by
      rw [mul_one, ← mul_left_comm (1 / N), hs, mul_one]
    exact hC ▸ hD.deriv
  · rcases hσ with rfl | rfl
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop (N + N)] with t ht
      simpa only [h, one_mul] using (hr t ht).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp only [h, neg_one_mul, hl _ (show -t ≤ N by linarith), neg_zero]

private theorem signed_band {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) [Fact (1 ≤ p)]
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (mSeq : Fin 2 → ℕ → Radon.LocalSigned Q) (vSeq : Fin 2 → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b 2 (by omega) mSeq vSeq)
    (hpos : ∀ i j, (mSeq i j).neg = 0) (hrec : IsCenteredFieldWithRecessionRate Q p hp hpn b)
    (m : Radon.LocalSigned Q) (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hd : ∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → m.pos E = 0)
    (i : Fin 2) (v vt : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ))
    (hv : IsLocalFluxLimit Q p hp hpn (vSeq i) v H) (hvt : IsLocalTruncationRep Q p v vt)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K) (hKQ : K ⊆ Q)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    let band := fun N : Set.Ici (1 : ℝ) => K ∩ {x | (N : ℝ) < σ * v x ∧ σ * v x < 2 * N}
    (∀ N, IntegrableOn (fun x => len (H x) ^ p) (band N)) ∧
    Tendsto (fun N : Ici (1 : ℝ) => (1 / (N : ℝ)) * ∫ x in band N, len (H x) ^ p) atTop (𝓝 0) := by
  classical
  intro band
  have hD : IsLocalCapacitaryDecomposition p m.pos m.pos 0 :=
    ⟨by simp, hd, ∅, MeasurableSet.empty, by simpa using (isPolar_empty (n := n) (p := p) (by
        linarith)),
      by simp⟩
  have hv1 := (hv.choose_spec.2.1 1 le_rfl (by linarith [(sStar_spec n p hp hpn).1])).1
  have hvMeas := (locallyIntegrableOn_of_memLpLoc hv1.1).aestronglyMeasurable
  have hHMeas := (locallyIntegrableOn_of_memLpLoc hv1.2.1).aestronglyMeasurable
  obtain ⟨φ, hφ, hφc, hφQ, hφ01, U, -, hKU, -, hφ1⟩ :=
    exists_smooth_cutoff_eq_one Q.isOpen hK hKQ
  have hφLip : ∃ L : ℝ≥0, LipschitzWith L φ :=
    hφ.lipschitzWith_of_hasCompactSupport hφc (by simp)
  have hc := lem_cv_local Q p hp hpn b 2 (by omega) mSeq vSeq hL hpos hrec m hm i v H hv
  obtain ⟨ν, Λ, hb⟩ := hL.1
  have hb₀ := (fieldlem Q p hp hpn ν Λ b hb).1
  let dφ := fun x => WithLp.ofLp (smoothGradient φ x)
  let a := fun x => dot (b x (H x)) (dφ x)
  have ha : IntegrableOn a (Q : Set (Fin n → ℝ)) := (hc.2.1 φ hφLip hφc hφQ).1
  let h := fun (N : Ici (1 : ℝ)) (t : ℝ) =>
    σ * ramp N N (zero_lt_one.trans_le N.property) (σ * t)
  have hprops (N : Ici (1 : ℝ)) := signed_ramp_properties N (zero_lt_one.trans_le N.property) σ hσ
  let fluxTerm := fun (N : Ici (1 : ℝ)) x => deriv (h N) (v x) * φ x * dot (b x (H x)) (H x)
  let smoothTerm := fun (N : Ici (1 : ℝ)) x => h N (v x) * a x
  let measureTerm := fun (N : Ici (1 : ℝ)) (x : Q) => h N (vt x) * φ x
  have hcv (N : Ici (1 : ℝ)) :
      IntegrableOn (fluxTerm N) (Q : Set (Fin n → ℝ)) ∧
      IntegrableOn (smoothTerm N) (Q : Set (Fin n → ℝ)) ∧
      Integrable (measureTerm N) m.pos ∧
      (∫ x in (Q : Set (Fin n → ℝ)), fluxTerm N x) +
        (∫ x in (Q : Set (Fin n → ℝ)), smoothTerm N x) = ∫ x, measureTerm N x ∂m.pos := by
    obtain ⟨L, hLh⟩ := (hprops N).1
    obtain ⟨ell, hell⟩ := (hprops N).2.2.2.2
    simpa only [fluxTerm, smoothTerm, measureTerm, a, dφ, integral_zero_measure,
      mul_zero, add_zero, true_and, integrable_zero_measure] using
      hc.1 m.pos 0 hD vt hvt φ hφLip hφc hφQ (h N) ⟨L, hLh⟩ (hprops N).2.1 ell hell
  have tendH (t : ℝ) : Tendsto (fun N => h N t) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    have htop : Tendsto (fun N : Ici (1 : ℝ) => (N : ℝ)) atTop atTop :=
      tendsto_comp_val_Ici_atTop.mpr tendsto_id
    filter_upwards [htop.eventually (eventually_ge_atTop (σ * t))] with N hN
    change 0 = σ * ramp N N (zero_lt_one.trans_le N.property) (σ * t)
    rw [(ramp_spec _ _ _).1 _ hN, mul_zero]
  have hds : Tendsto (fun N => ∫ x in (Q : Set (Fin n → ℝ)), smoothTerm N x) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Q : Set (Fin n → ℝ)))
        (F := smoothTerm) (f := fun _ => 0) (fun x => |a x|)
        (Eventually.of_forall fun N => (hcv N).2.1.aestronglyMeasurable)
        (Eventually.of_forall fun N => Eventually.of_forall fun x => by
          change ‖h N (v x) * a x‖ ≤ _
          rw [Real.norm_eq_abs, abs_mul]
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right ((hprops N).2.2.1 (v x)) (abs_nonneg (a x)))
        ha.abs (Eventually.of_forall fun x => by
          simpa [smoothTerm] using ((tendH (v x)).mul_const (a x))))
  have := m.pos_lf
  have hφInt : Integrable (fun x : Q => φ x) m.pos := by
    apply Continuous.integrable_of_hasCompactSupport (hφ.continuous.comp continuous_subtypeVal)
    apply HasCompactSupport.of_support_subset_isCompact
      (show IsCompact (Subtype.val ⁻¹' tsupport φ : Set Q) by
        rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
        · exact hφc
        · exact fun x hx => ⟨⟨x, hφQ hx⟩, rfl⟩)
    exact fun _ hx => subset_tsupport φ hx
  have hdm : Tendsto (fun N => ∫ x, measureTerm N x ∂m.pos) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (μ := m.pos)
        (F := measureTerm) (f := fun _ => 0) (fun x => |φ x|)
        (Eventually.of_forall fun N => (hcv N).2.2.1.aestronglyMeasurable)
        (Eventually.of_forall fun N => Eventually.of_forall fun x => by
          change ‖h N (vt x) * φ x‖ ≤ _
          rw [Real.norm_eq_abs, abs_mul]
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right ((hprops N).2.2.1 (vt x)) (abs_nonneg (φ x)))
        hφInt.abs (Eventually.of_forall fun x => by
          simpa [measureTerm] using ((tendH (vt x)).mul_const (φ x))))
  have hdf : Tendsto (fun N => ∫ x in (Q : Set (Fin n → ℝ)), fluxTerm N x) atTop (𝓝 0) := by
    have hconv := hdm.sub hds
    rw [sub_self] at hconv
    exact hconv.congr' (Eventually.of_forall fun N => by linarith [(hcv N).2.2.2])
  have hflux (N : Ici (1 : ℝ)) :
      ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)),
        fluxTerm N x = (if (N : ℝ) < σ * v x ∧ σ * v x < 2 * N then
          1 / (N : ℝ) * φ x * dot (b x (H x)) (H x) else 0) := by
    have hzero := (lem_chain Q p hp hpn).1 v H hv1 {σ * (N : ℝ), σ * ((N : ℝ) + N)}
      ((Set.finite_singleton _).insert _ |>.measure_zero volume)
    have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    filter_upwards [hzero] with x hx
    by_cases hends : σ * v x = (N : ℝ) ∨ σ * v x = (N : ℝ) + N
    · have hG : H x = 0 := hx (by
        have hmul : σ * (σ * v x) = v x := by rw [← mul_assoc, hs, one_mul]
        rcases hends with h₁ | h₂
        · exact Or.inl (by rw [← h₁, hmul])
        · exact Or.inr (by rw [← h₂, hmul]; exact Set.mem_singleton _))
      simp [fluxTerm, hG, dot]
    · have he := (hprops N).2.2.2.1 (v x) (fun hh => hends (Or.inl hh))
        (fun hh => hends (Or.inr hh))
      change deriv (h N) (v x) = _ at he
      simp only [fluxTerm, he, two_mul]
      split_ifs <;> simp
  have hband (N : Ici (1 : ℝ)) : band N ⊆ (Q : Set (Fin n → ℝ)) := fun _ hx => hKQ hx.1
  have hbnd (N : Ici (1 : ℝ)) :
      IntegrableOn (fun x => len (H x) ^ p) (band N) ∧
      0 ≤ (1 / (N : ℝ)) * ∫ x in band N, len (H x) ^ p ∧
      (1 / (N : ℝ)) * ∫ x in band N, len (H x) ^ p ≤
        ν⁻¹ * ∫ x in (Q : Set (Fin n → ℝ)), fluxTerm N x := by
    have hμ : volume.restrict (band N) ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
      Measure.restrict_mono (hband N) le_rfl
    have hν := hb.2.1
    have hNp : 0 < (N : ℝ) := zero_lt_one.trans_le N.property
    have hνN : 0 < ν * (1 / (N : ℝ)) := mul_pos hν (one_div_pos.mpr hNp)
    have hposf : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), 0 ≤ fluxTerm N x := by
      filter_upwards [hflux N, hb₀] with x hx hb
      rw [hx]
      split_ifs
      · exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hNp.le) (hφ01 x).1)
          ((mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg _) _)).trans (hb.2 _))
      · exact le_rfl
    have hBm : NullMeasurableSet (band N) (volume.restrict (Q : Set (Fin n → ℝ))) :=
      hK.isClosed.measurableSet.nullMeasurableSet.inter
        ((nullMeasurableSet_lt aemeasurable_const
          (hvMeas.aemeasurable.const_mul σ)).inter
        (nullMeasurableSet_lt (hvMeas.aemeasurable.const_mul σ) aemeasurable_const))
    have hmem : ∀ᵐ x ∂volume.restrict (band N), x ∈ band N := by
      rw [← Measure.restrict_restrict_of_subset (hband N)]
      exact ae_restrict_mem₀ hBm
    have hdomb : ∀ᵐ x ∂volume.restrict (band N),
        len (H x) ^ p ≤ (ν * (1 / (N : ℝ)))⁻¹ * fluxTerm N x := by
      filter_upwards [ae_mono hμ (hflux N), ae_mono hμ hb₀, hmem] with x hx hbx hxb
      have hbv : (N : ℝ) < σ * v x ∧ σ * v x < 2 * N := hxb.2
      rw [hx, ite_eq_left hbv, hφ1 x (hKU hxb.1), mul_one, ← mul_le_mul_iff_right₀ hνN,
          mul_inv_cancel_left₀ hνN.ne']
      calc
        _ = (1 / (N : ℝ)) * (ν * len (H x) ^ p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hbx.2 _) (one_div_nonneg.mpr hNp.le)
    have hfi : Integrable (fun x => (ν * (1 / (N : ℝ)))⁻¹ * fluxTerm N x)
        (volume.restrict (band N)) :=
      ((show Integrable (fluxTerm N) (volume.restrict (Q : Set (Fin n → ℝ))) from
        (hcv N).1).mono_measure hμ).const_mul _
    have hbint : IntegrableOn (fun x => len (H x) ^ p) (band N) := by
      refine hfi.mono' ?_ ?_
      · exact ((continuous_len.comp_aestronglyMeasurable (hHMeas.mono_measure
          hμ)).aemeasurable.pow_const p).aestronglyMeasurable
      · filter_upwards [hdomb] with x hx
        simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (len_nonneg (H x)) p)] using hx
    have hI := integral_mono_ae hbint hfi hdomb
    rw [integral_const_mul] at hI
    have hfmono := integral_mono_measure hμ hposf (hcv N).1
    refine ⟨hbint, mul_nonneg (one_div_nonneg.mpr hNp.le)
      (integral_nonneg fun x => Real.rpow_nonneg (len_nonneg (H x)) _), ?_⟩
    calc
      _ ≤ (1 / (N : ℝ)) * ((ν * (1 / (N : ℝ)))⁻¹ * ∫ x in band N, fluxTerm N x) :=
        mul_le_mul_of_nonneg_left hI (one_div_nonneg.mpr hNp.le)
      _ = ν⁻¹ * ∫ x in band N, fluxTerm N x := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hfmono (inv_nonneg.mpr hν.le)
  exact ⟨fun N => (hbnd N).1, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using hdf.const_mul ν⁻¹)
    (fun N => (hbnd N).2.1) (fun N => (hbnd N).2.2)⟩

/-- `localprop#stepb1`: for each limit in the diffuse case both signed
bands have energy `o(N)`, and hence the absolute band does too. -/
theorem localprop.stepb1 {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (mSeq : Fin 2 → ℕ → Radon.LocalSigned Q) (vSeq : Fin 2 → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b 2 (by omega) mSeq vSeq)
    (hpos : ∀ i j, (mSeq i j).neg = 0) (hrec : IsCenteredFieldWithRecessionRate Q p hp hpn b)
    (m : Radon.LocalSigned Q) (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (v : Fin 2 → (Fin n → ℝ) → ℝ) (H : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ))
    (hv : ∀ i, IsLocalFluxLimit Q p hp hpn (vSeq i) (v i) (H i)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → m.pos E = 0) →
    ∀ vt : Fin 2 → (Fin n → ℝ) → ℝ, (∀ i, IsLocalTruncationRep Q p (v i) (vt i)) →
    ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ Q → ∀ i : Fin 2,
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        let band := fun N : Ici (1 : ℝ) => K ∩ {x | (N : ℝ) < σ * v i x ∧ σ * v i x < 2 * N}
        (∀ N, IntegrableOn (fun x => len (H i x) ^ p) (band N)) ∧
        Tendsto (fun N : Ici (1 : ℝ) => (1 / (N : ℝ)) * ∫ x in band N, len (H i x) ^ p) atTop (𝓝
            0)) ∧
      (let band := fun N : Ici (1 : ℝ) => K ∩ {x | (N : ℝ) < |v i x| ∧ |v i x| < 2 * N}
       (∀ N, IntegrableOn (fun x => len (H i x) ^ p) (band N)) ∧
       Tendsto (fun N : Ici (1 : ℝ) => (1 / (N : ℝ)) * ∫ x in band N, len (H i x) ^ p) atTop (𝓝
           0)) := by
  classical
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro hd vt hvt K hK hKQ i
  have hs := signed_band Q p hp hpn b mSeq vSeq hL hpos hrec m hm hd i (v i) (vt i)
    (H i) (hv i) (hvt i) K hK hKQ
  refine ⟨hs, ?_⟩
  obtain ⟨hP, hPlim⟩ := hs 1 (Or.inl rfl)
  obtain ⟨hM, hMlim⟩ := hs (-1) (Or.inr rfl)
  let B := fun (σ : ℝ) (N : Ici (1 : ℝ)) =>
    K ∩ {x | (N : ℝ) < σ * v i x ∧ σ * v i x < 2 * N}
  have hsplit (N : Ici (1 : ℝ)) :
      K ∩ {x | (N : ℝ) < |v i x| ∧ |v i x| < 2 * N} = B 1 N ∪ B (-1) N := by
    ext x
    simp only [B, mem_inter_iff, mem_ofPred_eq, mem_union, one_mul, neg_one_mul]
    have hNp : 0 < (N : ℝ) := zero_lt_one.trans_le N.property
    rcases le_total 0 (v i x) with h | h
    · rw [abs_of_nonneg h]
      have : ¬ (↑N : ℝ) < -v i x := by linarith
      tauto
    · rw [abs_of_nonpos h]
      have : ¬ (↑N : ℝ) < v i x := by linarith
      tauto
  have hdis (N : Ici (1 : ℝ)) : Disjoint (B 1 N) (B (-1) N) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hplus : (N : ℝ) < v i x := by simpa using hx.2.1
    have hminus : (N : ℝ) < -v i x := by simpa using hy.2.1
    linarith [show 1 ≤ (N : ℝ) from N.property]
  have hbsub (σ : ℝ) (N : Ici (1 : ℝ)) : B σ N ⊆ (Q : Set (Fin n → ℝ)) :=
    fun _ hx => hKQ hx.1
  have hvm := (locallyIntegrableOn_of_memLpLoc
    (((hv i).choose_spec.2.1 1 le_rfl (by linarith [(sStar_spec n p hp
        hpn).1])).1.1)).aestronglyMeasurable
  have hBm (σ : ℝ) (N : Ici (1 : ℝ)) :
      NullMeasurableSet (B σ N) (volume.restrict (Q : Set (Fin n → ℝ))) :=
    hK.isClosed.measurableSet.nullMeasurableSet.inter
      ((nullMeasurableSet_lt aemeasurable_const (hvm.aemeasurable.const_mul σ)).inter
      (nullMeasurableSet_lt (hvm.aemeasurable.const_mul σ) aemeasurable_const))
  refine ⟨?_, ?_⟩
  · intro N
    change IntegrableOn _ (K ∩ {x | (N : ℝ) < |v i x| ∧ |v i x| < 2 * N})
    rw [hsplit N]
    exact (hP N).union (hM N)
  have hl := hPlim.add hMlim
  rw [add_zero] at hl
  refine hl.congr' (Eventually.of_forall fun N => ?_)
  change (1 / (N : ℝ)) * (∫ x in B 1 N, len (H i x) ^ p) +
    (1 / (N : ℝ)) * (∫ x in B (-1) N, len (H i x) ^ p) =
      (1 / (N : ℝ)) * ∫ x in K ∩ {x | (N : ℝ) < |v i x| ∧ |v i x| < 2 * N}, len (H i x) ^ p
  rw [hsplit N, ← Measure.restrict_restrict_of_subset (union_subset (hbsub 1 N) (hbsub (-1) N)),
    Measure.restrict_union₀ (hdis N).aedisjoint (hBm (-1) N),
    Measure.restrict_restrict_of_subset (hbsub 1 N),
    Measure.restrict_restrict_of_subset (hbsub (-1) N), integral_add_measure (hP N) (hM N),
    mul_add]

end PLaplace.Paper

end
