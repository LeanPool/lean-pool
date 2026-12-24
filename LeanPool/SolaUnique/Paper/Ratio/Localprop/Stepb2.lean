/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Localprop.Caseb

import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Paper.Prelim.Qc
import LeanPool.SolaUnique.Paper.Prelim.Qc.Identities
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Testing.LocalTesting.Truncation

/-! # Localprop: Stepb2 -/

public section

open Filter MeasureTheory Set Topology PLaplace.Testing
open scoped NNReal ENNReal

namespace PLaplace.Paper

private theorem cutoff_lipschitz (N : ℝ) (hN : 0 < N) :
    ∃ C : ℝ≥0, LipschitzWith C (evenCutoffN N hN) := by
  have hscale := lipschitzWith_smul (β := ℝ) (N⁻¹ : ℝ)
  have hbase := ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).sub
    (LipschitzWith.const N)).max_const 0
  have hRamp : LipschitzWith (‖(N⁻¹ : ℝ)‖₊ * (1 + 0)) (ramp N N hN) := by
    unfold ramp
    simpa only [Function.comp_def, id_eq, smul_eq_mul, div_eq_mul_inv, mul_comm N⁻¹]
      using (hscale.comp hbase).const_min 1
  have hNeg : LipschitzWith 1 (fun t : ℝ => -t) := by
    simpa using (lipschitzWith_smul (β := ℝ) (-1 : ℝ))
  exact ⟨_, ((LipschitzWith.const (1 : ℝ)).sub hRamp).sub (hRamp.comp hNeg)⟩

private theorem cutoff_bounds (N : ℝ) (hN : 0 < N) (t : ℝ) :
    0 ≤ evenCutoffN N hN t ∧ evenCutoffN N hN t ≤ 1 := by
  have hR (s : ℝ) : 0 ≤ ramp N N hN s ∧ ramp N N hN s ≤ 1 :=
    ⟨by unfold ramp; positivity, min_le_left _ _⟩
  have hl := (ramp_spec N N hN).1
  unfold evenCutoffN evenCutoff
  rcases le_total t 0 with ht | ht
  · rw [hl _ (ht.trans hN.le), sub_zero]
    exact ⟨sub_nonneg.mpr (hR _).2, sub_le_self _ (hR _).1⟩
  · rw [hl _ (by linarith : -t ≤ N), sub_zero]
    exact ⟨sub_nonneg.mpr (hR _).2, sub_le_self _ (hR _).1⟩

private theorem cutoff_deriv_zero_outer (N : ℝ) (hN : 0 < N) {s : ℝ}
    (hs : N + N < |s|) : deriv (evenCutoffN N hN) s = 0 := by
  refine ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hs)] with t ht
  exact (evenCutoff_spec N N hN hN).2.2.1 t ht.le

private theorem local_truncation_jet {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 1 < p) {v : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : MemSobolevLoc Q 1 le_rfl v H) (M : ℝ) (hM : 0 < M)
    (henergy : ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ Q →
      IntegrableOn (fun x => len (if |v x| < M then H x else 0) ^ p) K) :
    MemSobolevLoc Q p hp.le (fun x => trunc M hM (v x))
      (fun x => if |v x| < M then H x else 0) := by
  have hW := trunc_locJet le_rfl M hM hv
  refine ⟨?_, ?_, hW.2.2⟩
  · intro V hVc hVQ
    have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 ((measure_mono
      (subset_closure : (V : Set (Fin n → ℝ)) ⊆ closure (V : Set (Fin n → ℝ)))).trans_lt
        hVc.measure_lt_top).ne
    exact MemLp.of_bound (hW.1 V hVc hVQ).aestronglyMeasurable M
      (ae_of_all _ fun x => abs_trunc_le_height M hM (v x))
  · intro V hVc hVQ
    have hMeas := (hW.2.1 V hVc hVQ).aestronglyMeasurable
    apply (integrable_norm_rpow_iff hMeas (ENNReal.ofReal_pos.2 (by linarith)).ne'
      ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
    refine ((henergy _ hVc hVQ).mono_set subset_closure).mono'
        (hMeas.norm.aemeasurable.pow_const p).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_len _) (by linarith)

private theorem cutoff_test_jet {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (v₁ v₂ : (Fin n → ℝ) → ℝ)
    (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)) (η : (Fin n → ℝ) → ℝ)
    {C : ℝ≥0} (hη : LipschitzWith C η) (hηc : HasCompactSupport η) (hηQ : tsupport η ⊆ Q)
    (N : ℝ) (hN : 0 < N) (k : ℝ) (hk : 0 < k)
    (hv₁ : MemSobolevLoc Q 1 le_rfl v₁ H₁) (hv₂ : MemSobolevLoc Q 1 le_rfl v₂ H₂)
    (h₁ : MemSobolevLoc Q p (by linarith) (fun x => trunc (2 * N) (by positivity) (v₁ x))
      (fun x => if |v₁ x| < 2 * N then H₁ x else 0))
    (h₂ : MemSobolevLoc Q p (by linarith) (fun x => trunc (2 * N) (by positivity) (v₂ x))
      (fun x => if |v₂ x| < 2 * N then H₂ x else 0)) :
    let χ := evenCutoffN N hN
    let ψ := fun x => η x * χ (v₁ x) * χ (v₂ x) * trunc k hk (v₁ x - v₂ x)
    let Ψ := fun x =>
      (χ (v₁ x) * χ (v₂ x) * trunc k hk (v₁ x - v₂ x)) • WithLp.ofLp (smoothGradient η x) +
      (η x * χ (v₁ x) * χ (v₂ x)) • (if |v₁ x - v₂ x| < k then H₁ x - H₂ x else 0) +
      (η x * trunc k hk (v₁ x - v₂ x)) •
        ((deriv χ (v₁ x) * χ (v₂ x)) • H₁ x + (χ (v₁ x) * deriv χ (v₂ x)) • H₂ x)
    MemSobolev Q p (by linarith) ψ Ψ ∧
    MemLp ψ ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) ∧
    HasCompactSupport ψ ∧ tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) := by
  classical
  intro χ ψ Ψ
  let T := trunc (2 * N) (by positivity)
  let a := fun x => T (v₁ x)
  let b := fun x => T (v₂ x)
  let A := fun x => if |v₁ x| < 2 * N then H₁ x else 0
  let B := fun x => if |v₂ x| < 2 * N then H₂ x else 0
  let Dη := fun x => WithLp.ofLp (smoothGradient η x)
  let c₁ := fun x => χ (a x)
  let c₂ := fun x => χ (b x)
  let Dc₁ := fun x => deriv χ (a x) • A x
  let Dc₂ := fun x => deriv χ (b x) • B x
  let t := fun x => trunc k hk (a x - b x)
  let Dt := fun x => if |a x - b x| < k then A x - B x else 0
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨L, hχ⟩ := cutoff_lipschitz N hN
  have hχ0 (s : ℝ) (hs : 2 * N ≤ |s|) : χ s = 0 :=
    (evenCutoff_spec N N hN hN).2.2.1 s (by linarith)
  have hχT (s : ℝ) : χ (T s) = χ s := by
    by_cases h : |s| < 2 * N
    · have hT : T s = s := by
        obtain ⟨h₁, h₂⟩ := abs_lt.mp h
        simp [T, trunc, min_eq_left h₂.le, max_eq_right h₁.le]
      rw [hT]
    · have ht : |T s| = 2 * N := by
        rcases le_abs.mp (le_of_not_gt h) with hs | hs
        · have hmin : min s (2 * N) = 2 * N := min_eq_right hs
          simp [T, trunc, hmin, max_eq_right (by linarith : -(2 * N) ≤ 2 * N), abs_of_pos hN]
        · have hmin : min s (2 * N) = s := min_eq_left (by linarith)
          simp [T, trunc, hmin, max_eq_left (by linarith : s ≤ -(2 * N)), abs_of_pos hN]
      rw [hχ0 _ ht.ge, hχ0 _ (le_of_not_gt h)]
  have hsup (s : ℝ) (hs : |s| < 2 * N) : T s = s := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hs
    simp [T, trunc, min_eq_left h₂.le, max_eq_right h₁.le]
  have hψeq : (fun x => η x * c₁ x * c₂ x * t x) = ψ := by
    funext x
    change η x * χ (T (v₁ x)) * χ (T (v₂ x)) * trunc k hk (T (v₁ x) - T (v₂ x)) = _
    rw [hχT, hχT]
    by_cases hxa : |v₁ x| < 2 * N
    · by_cases hxb : |v₂ x| < 2 * N
      · simp [ψ, hsup _ hxa, hsup _ hxb]
      · simp [ψ, hχ0 _ (le_of_not_gt hxb)]
    · simp [ψ, hχ0 _ (le_of_not_gt hxa)]
  have hc₁ : MemSobolevLoc Q p hp1 c₁ Dc₁ := lipschitz_comp_locJet hp1 h₁ hχ
  have hc₂ : MemSobolevLoc Q p hp1 c₂ Dc₂ := lipschitz_comp_locJet hp1 h₂ hχ
  have ht : MemSobolevLoc Q p hp1 t Dt := trunc_locJet hp1 k hk (memSobolevLoc_sub hp1 h₁ h₂)
  obtain ⟨Cη, hCη⟩ := hη.continuous.norm.bddAbove_range_of_hasCompactSupport hηc.norm
  have hηB (x) : ‖η x‖ ≤ Cη := hCη (mem_range_self x)
  have hDL : HasWeakGradient Q η Dη := by
    apply hasWeakGradient_congr_ae (hasWeakGradient_of_lipschitz hη) (EventuallyEq.rfl)
    filter_upwards [ae_mono Measure.restrict_le_self (hη.ae_differentiableAt (μ := volume))]
        with x hx
    funext j
    rw [hx.lineDeriv_eq_fderiv]
    rfl
  have hηloc : MemSobolevLoc Q p hp1 η Dη := by
    refine ⟨fun V hVc _ => memLp_of_continuous hη.continuous hVc _, ?_, hDL⟩
    intro V hVc hVQ
    have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
    have hline : MemLp (fun x (j : Fin n) => lineDeriv ℝ η x (Pi.single j 1))
        (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ))) := memLp_lipschitzGrad hη _
    refine hline.ae_eq ?_
    filter_upwards [ae_mono Measure.restrict_le_self (hη.ae_differentiableAt (μ := volume))]
        with x hx
    funext j
    rw [hx.lineDeriv_eq_fderiv]
    rfl
  have cBound (s : ℝ) : ‖χ s‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (cutoff_bounds N hN s).1]
    exact (cutoff_bounds N hN s).2
  have hηtop (V : TopologicalSpace.Opens (Fin n → ℝ)) :
      MemLp η ⊤ (volume.restrict (V : Set (Fin n → ℝ))) :=
    memLp_top_of_bound hη.continuous.aestronglyMeasurable _ (ae_of_all _ hηB)
  have hctop (F : (Fin n → ℝ) → ℝ) (HF : (Fin n → ℝ) → (Fin n → ℝ))
      (hF : MemSobolevLoc Q p hp1 F HF) (hF1 : ∀ x, ‖F x‖ ≤ 1) :=
    fun (V : TopologicalSpace.Opens (Fin n → ℝ)) hVc hVQ =>
      memLp_top_of_bound (hF.1 V hVc hVQ).aestronglyMeasurable 1 (ae_of_all _ hF1)
  have httop (V : TopologicalSpace.Opens (Fin n → ℝ)) hVc hVQ :
      MemLp t ⊤ (volume.restrict (V : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (ht.1 V hVc hVQ).aestronglyMeasurable k
      (ae_of_all _ fun x => abs_trunc_le_height _ hk (a x - b x))
  let C₁ := fun x => η x • Dc₁ x + c₁ x • Dη x
  let C₂ := fun x => (η x * c₁ x) • Dc₂ x + c₂ x • C₁ x
  let J := fun x => (η x * c₁ x * c₂ x) • Dt x + t x • C₂ x
  have hp₁ := bounded_mul_locJet hp1 hηloc hc₁ (fun V _ _ => hηtop V)
    (hctop c₁ Dc₁ hc₁ fun x => cBound (a x))
  have hp₂ := bounded_mul_locJet hp1 hp₁.1 hc₂ hp₁.2
    (hctop c₂ Dc₂ hc₂ fun x => cBound (b x))
  have hprod : MemSobolevLoc Q p hp1 (fun x => η x * c₁ x * c₂ x * t x) J :=
    (bounded_mul_locJet hp1 hp₂.1 ht hp₂.2 httop).1
  have hzero₁ := (lem_chain Q p hp hpn).1 v₁ H₁ hv₁ {2 * N, -(2 * N)}
    ((Set.finite_singleton _).insert _ |>.measure_zero volume)
  have hzero₂ := (lem_chain Q p hp hpn).1 v₂ H₂ hv₂ {2 * N, -(2 * N)}
    ((Set.finite_singleton _).insert _ |>.measure_zero volume)
  have hslope (s : ℝ) (G : Fin n → ℝ) (hz : s ∈ ({2 * N, -(2 * N)} : Set ℝ) → G = 0)
      (hs : ¬ |s| < 2 * N) : deriv χ s • G = 0 := by
    by_cases he : |s| = 2 * N
    · have hmem : s ∈ ({2 * N, -(2 * N)} : Set ℝ) := by
        rcases le_total 0 s with h | h
        · rw [abs_of_nonneg h] at he
          exact Or.inl he
        · rw [abs_of_nonpos h] at he
          exact Or.inr (by simp [show s = -(2 * N) by linarith])
      simp [hz hmem]
    · rw [cutoff_deriv_zero_outer N hN (by linarith [lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm
        he)]), zero_smul]
  have hJeq : J =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] Ψ := by
    filter_upwards [hzero₁, hzero₂] with x hz₁ hz₂
    by_cases hxa : |v₁ x| < 2 * N
    · by_cases hxb : |v₂ x| < 2 * N
      · funext j
        simp only [J, C₂, C₁, Dt, t, c₁, c₂, Dc₁, Dc₂, a, b, A, B,
          hsup _ hxa, hsup _ hxb, ite_eq_left hxa, ite_eq_left hxb, Ψ, Dη, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · have hb0 := hχ0 _ (le_of_not_gt hxb)
        have hbs := hslope _ _ hz₂ hxb
        simp only [J, C₂, C₁, c₁, c₂, Dc₁, Dc₂, b, B, hχT, hb0, ite_eq_right hxb,
          smul_zero, zero_smul, add_zero, mul_zero, zero_mul, zero_add, Ψ]
        have he : (χ (v₁ x) * deriv χ (v₂ x)) • H₂ x = 0 := by rw [mul_smul, hbs, smul_zero]
        simp [he]
    · have ha0 := hχ0 _ (le_of_not_gt hxa)
      have has := hslope _ _ hz₁ hxa
      simp only [J, C₂, C₁, c₁, c₂, Dc₁, Dc₂, a, A, hχT, ha0, ite_eq_right hxa,
        smul_zero, zero_smul, add_zero, mul_zero, zero_mul, zero_add, Ψ]
      have he : (deriv χ (v₁ x) * χ (v₂ x)) • H₁ x = 0 := by
        rw [mul_comm, mul_smul, has, smul_zero]
      simp [he]
  have hpLoc : MemSobolevLoc Q p hp1 ψ Ψ :=
    memSobolevLoc_congr hprod (fun x _ => congrFun hψeq x) hJeq
  have hψ0 : ∀ x, x ∉ tsupport η → ψ x = 0 := by
    intro x hx
    simp [ψ, image_eq_zero_of_notMem_tsupport hx]
  have hΨ0 : ∀ x, x ∉ tsupport η → Ψ x = 0 := by
    intro x hx
    have hz : Dη x = 0 := by
      funext j
      change fderiv ℝ η x (Pi.single j 1) = 0
      rw [fderiv_eq_zero_of_notMem subset_rfl hx]
      rfl
    simp [Ψ, image_eq_zero_of_notMem_tsupport hx, show WithLp.ofLp (smoothGradient η x) = 0 from hz]
  have hsupp : tsupport ψ ⊆ tsupport η :=
    closure_minimal (Function.support_subset_iff'.2 hψ0) (isClosed_tsupport _)
  have hmm (f : (Fin n → ℝ) → ℝ) (h : MemLpLoc Q p hp1 f)
      (hf : ∀ x, x ∉ tsupport η → f x = 0) :=
    memLp_of_vanish (Q : Set (Fin n → ℝ)) (isClosed_tsupport _).measurableSet
      (memLp_of_isCompact h hηc hηQ) hf
  have hgs := memLp_of_vanish (Q : Set (Fin n → ℝ)) (isClosed_tsupport _).measurableSet
    (memLp_of_isCompact hpLoc.2.1 hηc hηQ) hΨ0
  have hψp := hmm ψ hpLoc.1 hψ0
  refine ⟨⟨hψp, hgs, hpLoc.2.2⟩, ?_, hηc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      hsupp, hsupp.trans hηQ⟩
  refine memLp_top_of_bound hψp.aestronglyMeasurable (Cη * k) (ae_of_all _ fun x => ?_)
  simp only [ψ, norm_mul]
  have h1 := mul_le_mul (hηB x) (cBound (v₁ x)) (norm_nonneg _) ((norm_nonneg _).trans (hηB x))
  have h2 := mul_le_mul (h1.trans_eq (mul_one _)) (cBound (v₂ x)) (norm_nonneg _)
    ((norm_nonneg _).trans (hηB x))
  exact mul_le_mul (h2.trans_eq (mul_one _)) (abs_trunc_le_height _ hk _) (norm_nonneg _)
    ((norm_nonneg _).trans (hηB x))

/-- `localprop#stepb2`: the product test is bounded, compactly supported
and Sobolev with the displayed gradient. Both renormalized test equations have the same
diffuse-measure integral. Their difference is zero. -/
theorem localprop.stepb2 {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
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
    ∀ (η : (Fin n → ℝ) → ℝ), (∃ C : ℝ≥0, LipschitzWith C η) →
      HasCompactSupport η → tsupport η ⊆ Q →
    ∀ (N : ℝ) (hN : 1 ≤ N) (k : ℝ) (hk : 0 < k),
    let χ := evenCutoffN N (zero_lt_one.trans_le hN)
    let w := fun x => v 0 x - v 1 x
    let ψ := fun x => η x * χ (v 0 x) * χ (v 1 x) * trunc k hk (w x)
    let Ψ := fun x =>
      (χ (v 0 x) * χ (v 1 x) * trunc k hk (w x)) • WithLp.ofLp (smoothGradient η x) +
      (η x * χ (v 0 x) * χ (v 1 x)) • (if |w x| < k then H 0 x - H 1 x else 0) +
      (η x * trunc k hk (w x)) •
        ((deriv χ (v 0 x) * χ (v 1 x)) • H 0 x + (χ (v 0 x) * deriv χ (v 1 x)) • H 1 x)
    MemSobolev Q p (by linarith) ψ Ψ ∧
    MemLp ψ ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) ∧
    HasCompactSupport ψ ∧ tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) ∧
    (∀ ψt : (Fin n → ℝ) → ℝ, IsLocalQuasiContinuousRep Q p ψ ψt →
      Integrable (fun x : Q => ψt x) m.pos ∧
      ∀ i : Fin 2, IntegrableOn (fun x => dot (b x (H i x)) (Ψ x)) (Q : Set (Fin n → ℝ)) ∧
        ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (H i x)) (Ψ x) = ∫ x : Q, ψt x ∂m.pos) ∧
    IntegrableOn (fun x => dot (b x (H 0 x) - b x (H 1 x)) (Ψ x)) (Q : Set (Fin n → ℝ)) ∧
    ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (H 0 x) - b x (H 1 x)) (Ψ x) = 0 := by
  classical
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro hd vt hvt η ⟨C, hη⟩ hηc hηQ N hN k hk χ w ψ Ψ
  have hNp : 0 < N := zero_lt_one.trans_le hN
  let M := 2 * N
  have hM : 0 < M := by positivity
  let T := trunc M hM
  let J := fun i x => if |v i x| < M then H i x else 0
  have hv1 i := ((hv i).choose_spec.2.1 1 le_rfl (by linarith [(sStar_spec n p hp hpn).1])).1
  have hJE i : MemSobolevLoc Q p (by linarith) (fun x => T (v i x)) (J i) := by
    refine local_truncation_jet (by linarith) (hv1 i) M hM ?_
    intro K hK hKQ
    obtain ⟨_, _, hbound⟩ := (lem_super Q p hp hpn b 2 (by omega) mSeq vSeq hL hpos m hm
      i (v i) (H i) (hv i)).2.1 K hK hKQ
    exact (hbound M hM (J i) (trunc_locJet le_rfl M hM (hv1 i))).1
  obtain ⟨hψ, hψtop, hψc, hψQ⟩ :=
    cutoff_test_jet Q p hp hpn (v 0) (v 1) (H 0) (H 1) η hη hηc hηQ N hNp k hk
      (hv1 0) (hv1 1) (hJE 0) (hJE 1)
  refine ⟨hψ, hψtop, hψc, hψQ, ?_⟩
  have hsupport : ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ Q ∧
      ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → ψ x = 0 :=
    ⟨tsupport ψ, hψc, hψQ, ae_of_all _ fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
  have hD : IsLocalCapacitaryDecomposition p m.pos m.pos 0 :=
    ⟨by simp, hd, ∅, MeasurableSet.empty, by simpa using (isPolar_empty (n := n) (p := p) (by
        linarith)),
      by simp⟩
  let f := evenCutoffN (3 * N) (by positivity)
  obtain ⟨Cf, hf⟩ := cutoff_lipschitz (3 * N) (by positivity)
  have hf₁ (s : ℝ) (hs : |s| ≤ M) : f s = 1 :=
    (evenCutoff_spec _ _ (by positivity) (by positivity)).2.1 s (by dsimp [M] at hs; linarith)
  have hfd (s : ℝ) (hs : |s| ≤ M) : deriv f s = 0 := by
    refine ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
    have hlt : |s| < 3 * N := by dsimp [M] at hs; linarith
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hlt)] with t ht
    exact (evenCutoff_spec _ _ (by positivity) (by positivity)).2.1 t ht.le
  have hfL : IsLipc f := by
    refine ⟨⟨Cf, hf⟩, HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(6 * N)) (b := 6 * N)) ?_⟩
    intro s hs
    apply abs_le.mp
    by_contra! h
    exact hs ((evenCutoff_spec _ _ (by positivity) (by positivity)).2.2.1 s (by linarith))
  have hχ0 (s : ℝ) (hs : M ≤ |s|) : χ s = 0 :=
    (evenCutoff_spec N N hNp hNp).2.2.1 s (by linarith [show M = 2 * N from rfl])
  have hψvanish : ∀ x, (M ≤ |v 0 x| ∨ M ≤ |v 1 x|) → ψ x = 0 := by
    intro x hx
    rcases hx with hx | hx <;> simp [ψ, hχ0 _ hx]
  have hglob (i : Fin 2) :
      (fun x => (deriv f (v i x) * ψ x) • H i x + f (v i x) • Ψ x)
        =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] Ψ := by
    refine ae_of_all _ fun x => ?_
    by_cases hx : |v i x| ≤ M
    · simp [hfd _ hx, hf₁ _ hx]
    have hα : M < |v i x| := lt_of_not_ge hx
    have hχd : deriv χ (v i x) = 0 := cutoff_deriv_zero_outer N hNp (by dsimp [M] at hα; linarith)
    fin_cases i
    · have h₀ : χ (v 0 x) = 0 := hχ0 _ hα.le
      have hD : deriv χ (v 0 x) = 0 := hχd
      simp [ψ, Ψ, h₀, hD]
    · have h₁ : χ (v 1 x) = 0 := hχ0 _ hα.le
      have hD : deriv χ (v 1 x) = 0 := hχd
      simp [ψ, Ψ, h₁, hD]
  have hψLoc : MemSobolevLoc Q p (by linarith) ψ Ψ :=
    ⟨fun V _ hVQ => hψ.1.mono_measure (Measure.restrict_mono (subset_closure.trans hVQ) le_rfl),
      fun V _ hVQ => hψ.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hVQ) le_rfl),
      hψ.2.2⟩
  have hqc := (lem_qc (n := n) p hp hpn).2.2.1
  obtain ⟨ψt₀, hψt₀, hψt₀ae, _⟩ := hqc Q ψ Ψ hψLoc
  have htest (i : Fin 2) (ψt : (Fin n → ℝ) → ℝ)
      (hψt : IsLocalQuasiContinuousRep Q p ψ ψt) :
      (fun x : Q => f (vt i x) * ψt x) =ᵐ[m.pos] (fun x : Q => ψt x) := by
    let g' := fun s : ℝ => max (|s| - M) 0
    have hg' : LipschitzWith 1 g' := by
      have hA : LipschitzWith 1 (abs : ℝ → ℝ) :=
        LipschitzWith.mk_one fun a b => by simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b
      simpa only [add_zero] using (hA.sub (LipschitzWith.const M)).max_const 0
    let R := trunc (4 * N) (by positivity)
    let J' := fun x => if |v i x| < 4 * N then H i x else 0
    have hR : MemSobolevLoc Q p (by linarith) (fun x => R (v i x)) J' := by
      refine local_truncation_jet (by linarith) (hv1 i) _ (by positivity) ?_
      intro K hK hKQ
      obtain ⟨_, _, hb⟩ := (lem_super Q p hp hpn b 2 (by omega) mSeq vSeq hL hpos m hm
        i (v i) (H i) (hv i)).2.1 K hK hKQ
      exact (hb _ (by positivity) J' (trunc_locJet le_rfl _ (by positivity) (hv1 i))).1
    obtain ⟨z', hz', hz'ae, _⟩ := hqc Q _ J' hR
    have hRte := hvt i (4 * N) (by positivity) z' ⟨hz', hz'ae⟩
    have hz'g : IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) (fun x => g' (z' x)) := by
      intro ε hε
      obtain ⟨U, hU, hcap, hcont⟩ := hz' ε hε
      exact ⟨U, hU, hcap, hg'.continuous.comp_continuousOn hcont⟩
    have hgW := lipschitz_comp_locJet (by linarith : 1 ≤ p) hR hg'
    have hψq := (lem_qc.identities (n := n) p hp hpn).2 Q ψ (fun x => g' (R (v i x))) Ψ
      (fun x => deriv g' (R (v i x)) • J' x) hψLoc hgW ψt (fun x => g' (z' x))
      hψt.1 hψt.2 hz'g (hz'ae.fun_comp g')
    have hvan : QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => 0 < g' (z' x) → ψt x = 0) := by
      apply hψq.2.2.2.2
      refine ae_of_all _ fun x hx => ?_
      have hw : M ≤ |v i x| := by
        have hT := abs_trunc_le (4 * N) (by positivity) (v i x)
        dsimp [g'] at hx
        have hp' : M < |R (v i x)| := by
          by_contra! hc
          rw [max_eq_right (sub_nonpos.mpr hc)] at hx
          exact lt_irrefl _ hx
        exact hp'.le.trans hT
      fin_cases i
      · exact hψvanish x (Or.inl hw)
      · exact hψvanish x (Or.inr hw)
    have hw' : QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
        (fun x => f (vt i x) * ψt x = ψt x) := by
      refine KT2_qe_mono (by linarith) (KT2_qe_and (by linarith) hRte hvan) ?_
      intro x _ ⟨h₀, h₁⟩
      by_cases hw : |vt i x| ≤ M
      · simp [hf₁ _ hw]
      · have hgt : M < |R (vt i x)| := by
          rcases le_total 0 (vt i x) with hl | hl
          · rw [abs_of_nonneg hl] at hw
            have hz0 : 0 ≤ min (vt i x) (4 * N) := le_min hl (by positivity)
            simp only [R, trunc, max_eq_right (show -(4 * N) ≤ min (vt i x) (4 * N) by linarith),
              abs_of_nonneg hz0, lt_min_iff]
            exact ⟨lt_of_not_ge hw, by dsimp [M]; linarith⟩
          · rw [abs_of_nonpos hl] at hw
            have hmin : min (vt i x) (4 * N) = vt i x := min_eq_left (by linarith)
            have hn0 : max (-(4 * N)) (vt i x) ≤ 0 := max_le (by linarith) hl
            simp only [R, trunc, hmin, abs_of_nonpos hn0, lt_neg, max_lt_iff]
            exact ⟨by dsimp [M]; linarith, by linarith⟩
        have hψ0 := h₁ (by rw [← h₀]; exact lt_max_of_lt_left (sub_pos.mpr hgt))
        simp [hψ0]
    apply Capacity.ae_of_qe_of_diffuse (by linarith) _ Q.isOpen.measurableSet hd
    exact isPolar_mono (fun x ⟨y, hy, hxy⟩ => hxy ▸ ⟨y.property, hy⟩) hw'
  have heq (ψt : (Fin n → ℝ) → ℝ) (hψt : IsLocalQuasiContinuousRep Q p ψ ψt) (i : Fin 2) :
      Integrable (fun x : Q => ψt x) m.pos ∧
      IntegrableOn (fun x => dot (b x (H i x)) (Ψ x)) (Q : Set (Fin n → ℝ)) ∧
      ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (H i x)) (Ψ x) = ∫ x : Q, ψt x ∂m.pos := by
    obtain ⟨hi, him, he⟩ :=
      (lem_cv_local Q p hp hpn b 2 (by omega) mSeq vSeq hL hpos hrec m hm i (v i) (H i) (hv i)).2.2
        m.pos 0 hD (vt i) (hvt i) f hfL ψ Ψ hψ hψtop hsupport ψt hψt
    have hg : (fun x => dot (b x (H i x)) ((deriv f (v i x) * ψ x) • H i x + f (v i x) • Ψ x))
        =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => dot (b x (H i x)) (Ψ x)) :=
      (hglob i).mono fun x hx => congrArg (dot (b x (H i x))) hx
    exact ⟨him.congr (htest i ψt hψt), hi.congr hg,
      (integral_congr_ae hg.symm).trans (he.trans (integral_congr_ae (htest i ψt hψt)))⟩
  refine ⟨fun ψt hψt => ⟨(heq ψt hψt 0).1, fun i => (heq ψt hψt i).2⟩, ?_⟩
  obtain ⟨_, hi₀, he₀⟩ := heq ψt₀ ⟨hψt₀, hψt₀ae⟩ 0
  obtain ⟨_, hi₁, he₁⟩ := heq ψt₀ ⟨hψt₀, hψt₀ae⟩ 1
  simp only [dot_sub_left]
  refine ⟨hi₀.sub hi₁, ?_⟩
  rw [integral_sub hi₀ hi₁, he₀, he₁, sub_self]

end PLaplace.Paper

end
