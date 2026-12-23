/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Localprop.Stepb2
public import LeanPool.SolaUnique.Paper.Ratio.Localprop.Stepb3

import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Localprop: Stepb4 -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PLaplace.Paper

private theorem cutoff_between (N : ℝ) (hN : 0 < N) (s : ℝ) :
    0 ≤ evenCutoffN N hN s ∧ evenCutoffN N hN s ≤ 1 := by
  have hb (t : ℝ) : 0 ≤ ramp N N hN t ∧ ramp N N hN t ≤ 1 :=
    ⟨by unfold ramp; positivity, min_le_left _ _⟩
  have hl := (ramp_spec N N hN).1
  unfold evenCutoffN evenCutoff
  rcases le_total s 0 with hs | hs
  · rw [hl _ (hs.trans hN.le), sub_zero]
    exact ⟨sub_nonneg.mpr (hb _).2, sub_le_self _ (hb _).1⟩
  · rw [hl _ (by linarith : -s ≤ N), sub_zero]
    exact ⟨sub_nonneg.mpr (hb _).2, sub_le_self _ (hb _).1⟩

private theorem fatou_comparison {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : α → ℝ} {a : Ici (1 : ℝ) → α → ℝ} {d : ℝ}
    (ha : ∀ N, Integrable (a N) μ) (ha0 : ∀ N, 0 ≤ᵐ[μ] a N)
    (hA0 : 0 ≤ᵐ[μ] A) (he : ∀ᵐ x ∂μ, ∀ᶠ N in atTop, a N x = A x)
    (hl : Tendsto (fun N => ∫ x, a N x ∂μ) atTop (𝓝 d)) :
    Integrable A μ ∧ ∫ x, A x ∂μ ≤ d := by
  have hAm : AEStronglyMeasurable A μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N => (ha N).aestronglyMeasurable)
      (he.mono fun _ hx => tendsto_const_nhds.congr' (hx.mono fun _ h => h.symm))
  have hd0 : 0 ≤ d := ge_of_tendsto' hl fun N => integral_nonneg_of_ae (ha0 N)
  have he' : (fun x => liminf (fun N => ENNReal.ofReal (a N x)) atTop)
      =ᵐ[μ] (fun x => ENNReal.ofReal (A x)) :=
    he.mono fun x hx => (tendsto_const_nhds.congr' (hx.mono fun _ h => congrArg ENNReal.ofReal
        h.symm)).liminf_eq
  have hfat := lintegral_liminf_le' (μ := μ) (u := (atTop : Filter (Ici (1 : ℝ))))
    (f := fun N x => ENNReal.ofReal (a N x)) (fun N => (ha N).aemeasurable.ennreal_ofReal)
  have hu : ∫⁻ x, ENNReal.ofReal (A x) ∂μ ≤ ENNReal.ofReal d := by
    refine (lintegral_congr_ae he'.symm).trans_le (hfat.trans_eq ?_)
    have heq (N : Ici (1 : ℝ)) : (∫⁻ x, ENNReal.ofReal (a N x) ∂μ) =
        ENNReal.ofReal (∫ x, a N x ∂μ) := (ofReal_integral_eq_lintegral_ofReal (ha N) (ha0 N)).symm
    simp_rw [heq]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl).liminf_eq
  have hAi : Integrable A μ :=
    ⟨hAm, (hasFiniteIntegral_iff_ofReal hA0).2 (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hAi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hAi hA0] at hu
  exact (ENNReal.ofReal_le_ofReal_iff hd0).1 hu

/-- `localprop#stepb4`: the two terms without differentiated cutoffs
sum to `o(1)`. The comparison inequality and the integrability of its terms follow by
dominated convergence and Fatou's lemma. -/
theorem localprop.stepb4 {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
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
    ∀ (k : ℝ) (hk : 0 < k) (η : (Fin n → ℝ) → ℝ), (∀ x, 0 ≤ η x) →
      (∃ C : ℝ≥0, LipschitzWith C η) → HasCompactSupport η → tsupport η ⊆ Q →
      let w := fun x => v 0 x - v 1 x
      let F := fun x => b x (H 0 x) - b x (H 1 x)
      let A := fun x => η x * (if |w x| < k then dot (F x) (H 0 x - H 1 x) else 0)
      let B := fun x => trunc k hk (w x) * dot (F x) (WithLp.ofLp (smoothGradient η x))
      let a := fun (N : Ici (1 : ℝ)) x =>
        evenCutoffN N (zero_lt_one.trans_le N.2) (v 0 x) * evenCutoffN N (zero_lt_one.trans_le
            N.2) (v 1 x)
      Tendsto (fun N => (∫ x in (Q : Set (Fin n → ℝ)), a N x * A x) +
        ∫ x in (Q : Set (Fin n → ℝ)), a N x * B x) atTop (𝓝 0) ∧
      IntegrableOn A (Q : Set (Fin n → ℝ)) ∧ IntegrableOn B (Q : Set (Fin n → ℝ)) ∧
      (∫ x in (Q : Set (Fin n → ℝ)), A x) + (∫ x in (Q : Set (Fin n → ℝ)), B x) ≤ 0 := by
  classical
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro hd vt hvt k hk η hη₀ hη hηc hηQ w F A B a
  let μ := volume.restrict (Q : Set (Fin n → ℝ))
  have hB : Integrable B μ := by
    have hc (i : Fin 2) := (lem_cv_local Q p hp hpn b 2 (by omega) mSeq vSeq hL hpos hrec
      m hm i (v i) (H i) (hv i)).2.1 η hη hηc hηQ
    have hF : Integrable (fun x => dot (F x) (WithLp.ofLp (smoothGradient η x))) μ := by
      have hi : Integrable (fun x => dot (b x (H 0 x)) (WithLp.ofLp (smoothGradient η x)) -
          dot (b x (H 1 x)) (WithLp.ofLp (smoothGradient η x))) μ := (hc 0).1.sub (hc 1).1
      exact hi.congr (ae_of_all _ fun x => (dot_sub_left ..).symm)
    have hvm (i : Fin 2) : AEStronglyMeasurable (v i) μ :=
      (locallyIntegrableOn_of_memLpLoc (((hv i).choose_spec.2.1 1 le_rfl
        (by linarith [(sStar_spec n p hp hpn).1])).1.1)).aestronglyMeasurable
    refine (hF.norm.const_mul k).mono'
      (((continuous_trunc k hk).comp_aestronglyMeasurable ((hvm 0).sub (hvm 1))).mul
        hF.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [show B x = trunc k hk (w x) * dot (F x) (WithLp.ofLp (smoothGradient η x)) from rfl,
          norm_mul]
      exact mul_le_mul_of_nonneg_right (abs_trunc_le_height k hk (w x)) (norm_nonneg _)
  have ha01 (N : Ici (1 : ℝ)) (x) : 0 ≤ a N x ∧ a N x ≤ 1 := by
    have h₀ := cutoff_between N (zero_lt_one.trans_le N.2) (v 0 x)
    have h₁ := cutoff_between N (zero_lt_one.trans_le N.2) (v 1 x)
    refine ⟨mul_nonneg h₀.1 h₁.1, ?_⟩
    simpa only [mul_one] using mul_le_mul h₀.2 h₁.2 h₁.1 zero_le_one
  have haev (x) : ∀ᶠ N in atTop, a N x = 1 := by
    have htop : Tendsto (fun N : Ici (1 : ℝ) => (N : ℝ)) atTop atTop :=
      tendsto_comp_val_Ici_atTop.mpr tendsto_id
    filter_upwards [htop.eventually (eventually_ge_atTop (max |v 0 x| |v 1 x|))] with N hN
    have hc := (evenCutoff_spec N N (zero_lt_one.trans_le N.2) (zero_lt_one.trans_le N.2)).2.1
    change evenCutoffN _ _ (v 0 x) * evenCutoffN _ _ (v 1 x) = 1
    rw [show evenCutoffN N (zero_lt_one.trans_le N.2) (v 0 x) = 1 from hc _ ((le_max_left _
        _).trans hN),
      show evenCutoffN N (zero_lt_one.trans_le N.2) (v 1 x) = 1 from hc _ ((le_max_right _
          _).trans hN), mul_one]
  have hvm (i : Fin 2) : AEStronglyMeasurable (v i) μ :=
    (locallyIntegrableOn_of_memLpLoc (((hv i).choose_spec.2.1 1 le_rfl
      (by linarith [(sStar_spec n p hp hpn).1])).1.1)).aestronglyMeasurable
  have ham (N) : AEStronglyMeasurable (a N) μ := by
    have hχ : Continuous (evenCutoffN (N : ℝ) (zero_lt_one.trans_le N.2)) := by
      unfold evenCutoffN evenCutoff ramp
      fun_prop
    exact (hχ.comp_aestronglyMeasurable (hvm 0)).mul (hχ.comp_aestronglyMeasurable (hvm 1))
  have hbN (N) : Integrable (fun x => a N x * B x) μ := hB.norm.mono'
    ((ham N).mul hB.aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_of_nonneg (ha01 N x).1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha01 N x).2 (norm_nonneg (B x)))
  have hbLim : Tendsto (fun N => ∫ x, a N x * B x ∂μ) atTop (𝓝 (∫ x, B x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖B x‖)
      (Eventually.of_forall fun N => (hbN N).aestronglyMeasurable)
      (Eventually.of_forall fun N => ae_of_all _ fun x => ?_) hB.norm
      (ae_of_all _ fun x => tendsto_const_nhds.congr' ((haev x).mono fun N hx => by
        change B x = a N x * B x
        rw [hx, one_mul]))
    rw [norm_mul, Real.norm_of_nonneg (ha01 N x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha01 N x).2
  have hband (i : Fin 2) := (localprop.stepb1 Q p hp hpn b mSeq vSeq hL hpos hrec m hm
    v H hv hd vt hvt (tsupport η) hηc hηQ i).2
  obtain ⟨_, hcut⟩ := localprop.stepb3 Q p hp hpn b mSeq vSeq hL hpos m hm v H hv
    k hk η hη hηc hηQ hband
  let χ := fun (N : Ici (1 : ℝ)) => evenCutoffN N (zero_lt_one.trans_le N.2)
  let T := fun (i : Fin 2) (N : Ici (1 : ℝ)) x =>
    η x * trunc k hk (w x) * deriv (χ N) (v i x) * χ N (v (1 - i) x) * dot (F x) (H i x)
  have hTi (i N) : Integrable (T i N) μ := (hcut i).1 N
  have hTlim (i) : Tendsto (fun N => ∫ x, T i N x ∂μ) atTop (𝓝 0) := (hcut i).2
  have heq (N : Ici (1 : ℝ)) :
      Integrable (fun x => a N x * A x + a N x * B x + T 0 N x + T 1 N x) μ ∧
      (∫ x, (a N x * A x + a N x * B x + T 0 N x + T 1 N x) ∂μ) = 0 := by
    obtain ⟨_, _, _, _, _, hi, he⟩ :=
      localprop.stepb2 Q p hp hpn b mSeq vSeq hL hpos hrec m hm v H hv hd vt hvt η hη hηc hηQ N
          N.2 k hk
    have hid (x : Fin n → ℝ) :
        dot (F x) ((a N x * trunc k hk (w x)) • WithLp.ofLp (smoothGradient η x) +
          (η x * a N x) • (if |w x| < k then H 0 x - H 1 x else 0) +
          (η x * trunc k hk (w x)) •
            ((deriv (χ N) (v 0 x) * χ N (v 1 x)) • H 0 x +
              (χ N (v 0 x) * deriv (χ N) (v 1 x)) • H 1 x)) =
          a N x * A x + a N x * B x + T 0 N x + T 1 N x := by
      simp only [dot_add_right, dot_smul, A, B, T, show (1 - 0 : Fin 2) = 1 from rfl,
        show (1 - 1 : Fin 2) = 0 from rfl]
      split_ifs
      · ring
      · rw [dot_zero]
        ring
    have hΨ (x : Fin n → ℝ) :
        η x * χ N (v 0 x) * χ N (v 1 x) = η x * a N x := by unfold a χ; ring
    simp only [← hid]
    exact ⟨hi.congr (ae_of_all _ fun x => by
        simp only [hΨ, a, χ, w, F]), by
      simpa only [hΨ, a, χ, w, F] using he⟩
  have haN (N) : Integrable (fun x => a N x * A x) μ := by
    have hh := ((((heq N).1.sub (hTi 1 N)).sub (hTi 0 N)).sub (hbN N))
    exact hh.congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)
  have hsum (N) :
      (∫ x, a N x * A x ∂μ) + (∫ x, a N x * B x ∂μ) =
        -(∫ x, T 0 N x ∂μ) - (∫ x, T 1 N x ∂μ) := by
    have h := (heq N).2
    have hAB : Integrable (fun x => a N x * A x + a N x * B x) μ := (haN N).add (hbN N)
    have hABT : Integrable (fun x => a N x * A x + a N x * B x + T 0 N x) μ := hAB.add (hTi 0 N)
    rw [integral_add hABT (hTi 1 N), integral_add hAB (hTi 0 N), integral_add (haN N) (hbN N)] at h
    linarith only [h]
  have hlimit : Tendsto (fun N => (∫ x, a N x * A x ∂μ) + ∫ x, a N x * B x ∂μ) atTop (𝓝 0) := by
    simpa only [neg_zero, sub_zero] using ((hTlim 0).neg.sub (hTlim 1)).congr'
      (Eventually.of_forall fun N => (hsum N).symm)
  refine ⟨hlimit, ?_⟩
  obtain ⟨ν, Λ, hb⟩ := hL.1
  have hA₀ : 0 ≤ᵐ[μ] A := by
    filter_upwards [hb.2.2.2.2] with x hx
    dsimp [A]
    refine mul_nonneg (hη₀ x) ?_
    split_ifs
    · exact (mul_nonneg hb.2.1.le (Real.rpow_nonneg (len_nonneg _) _)).trans (hx 0 (H 0 x) (H 1
        x)).2
    · exact le_rfl
  have hlimA : Tendsto (fun N => ∫ x, a N x * A x ∂μ) atTop (𝓝 (-(∫ x, B x ∂μ))) := by
    simpa only [zero_sub] using (hlimit.sub hbLim).congr'
      (Eventually.of_forall fun N => add_sub_cancel_right _ _)
  obtain ⟨hA, hle⟩ :=
    fatou_comparison haN (fun N => hA₀.mono fun x hx => mul_nonneg (ha01 N x).1 hx) hA₀
      (ae_of_all _ fun x => (haev x).mono fun N hx => by change _ = _ * _; rw [hx, one_mul]) hlimA
  exact ⟨hA, hB, by linarith only [hle]⟩

end PLaplace.Paper

end
