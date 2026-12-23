/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.L1
public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Integral.Average
import LeanPool.SolaUnique.Paper.Flux.Comp.TruncTest
import LeanPool.SolaUnique.Paper.Prelim.Weak.Moments
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.GradientMoments
import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.ZeroCritical

/-!
# Comparison on a ball (`lem:comp`)

The setting is (L) (`SatisfiesLocalFluxAssumptions`) with
`m_{i,j} ≥ 0` for all `i, j`; the field `b` has the structure constants `ν, Λ`. The constant
`c ≡ c(n, p, ν, s)` is chosen after `n, p, ν, s` and before `Λ` and everything else.

For a fixed `i`, `j`, and a ball `B_R = B_R(x₀) ⋐ Q` (the closed ball lies in `Q`), `h_j` is given
by its defining properties: `h_j ∈ W^{1,p}(B_R)` with weak gradient `Dh_j`, `h_j - v_j ∈
W^{1,p}_0(B_R)` (some element of `zeroTraceSubspace` has value `h_j - v_j` a.e. on `B_R`), and
`h_j` is a weak solution of `-div b(x, Dh_j) = 0` in `B_R`. `Dv_j` is any weak gradient of `v_j`
in `W^{1,p}_loc(Q)`. Since `m_j ≥ 0`, `m_j(B_R)` is the mass of the open ball for the positive
Jordan part (finite, as `B̄_R` is a compact subset of `Q`). The integrability of `|Dv_j - Dh_j|^s`
on `B_R` is part of the conclusion.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace PLaplace.Paper

private theorem real_ball_power {n : ℕ} (a : Fin n → ℝ) {R : ℝ} (hR : 0 < R) (u : ℝ) :
    (volume.real (euclidBall a R : Set (Fin n → ℝ))) ^ u =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ u * R ^ ((n : ℝ) * u) := by
  rw [volume_real_euclidBall a hR, Real.mul_rpow (by positivity) measureReal_nonneg,
    ← Real.rpow_natCast, ← Real.rpow_mul hR.le, mul_comm]

private theorem mean_abs_poincare {n : ℕ} (hn : 2 ≤ n) :
    let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Fin n → ℝ) (R : ℝ), 0 < R →
      ∀ z : zeroTraceSubspace (euclidBall a R) 1,
        let B := (euclidBall a R : Set (Fin n → ℝ))
        (⨍ x in B, |(z : SobolevSpace (euclidBall a R) 1).value x|) ≤
          C * (R * (⨍ x in B, ‖(z : SobolevSpace (euclidBall a R) 1).grad x‖)) := by
  let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  let K := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hK : 0 < K := ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
    (Metric.nonempty_ball.2 one_pos)).ne' measure_ball_lt_top.ne
  obtain ⟨C₀, hC₀, hS⟩ := sobolev_zero hn 1 hn1
  refine ⟨C₀ * K ^ (1 / (n : ℝ)), by positivity, ?_⟩
  intro a R hR z B
  let μ := volume.restrict B
  let u := ⇑(z : SobolevSpace (euclidBall a R) 1).value
  let G := ⇑(z : SobolevSpace (euclidBall a R) 1).grad
  let q := (n : ℝ) / ((n : ℝ) - 1)
  have hq : 1 ≤ q := (le_div_iff₀ (sub_pos.mpr hn1)).2 (by linarith)
  have hμ : μ Set.univ = volume B := Measure.restrict_apply_univ _
  have hpower : 1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal = 1 / (n : ℝ) := by
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (zero_le_one.trans hq)]
    dsimp [q]
    field_simp
    ring
  obtain ⟨_, hSob⟩ := hS (euclidBall a R) z
  have hSob' : eLpNorm u (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C₀ * eLpNorm G 1 μ := by
    simpa [q, u, G, μ, B] using hSob
  have huM : AEStronglyMeasurable u μ := Lp.aestronglyMeasurable _
  have hle : eLpNorm u 1 μ ≤ ENNReal.ofReal C₀ * eLpNorm G 1 μ * volume B ^ (1 / (n : ℝ)) := by
    have e := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
      (p := 1) (q := ENNReal.ofReal q) (ENNReal.one_le_ofReal.mpr hq) huM
    rw [hpower, hμ] at e
    exact e.trans (mul_le_mul_left hSob' _)
  have hfinite : ENNReal.ofReal C₀ * eLpNorm G 1 μ * volume B ^ (1 / (n : ℝ)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (volume_euclidBall_ne_top a R))
    simpa [G, μ, B] using Lp.eLpNorm_ne_top (z : SobolevSpace (euclidBall a R) 1).grad
  have hGM : AEStronglyMeasurable G μ := Lp.aestronglyMeasurable _
  have hval : (eLpNorm u 1 μ).toReal = ∫ x, |u x| ∂μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm huM, ← integral_norm_eq_lintegral_eNorm huM]
    rfl
  have hgrad : (eLpNorm G 1 μ).toReal = ∫ x, ‖G x‖ ∂μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hGM, ← integral_norm_eq_lintegral_eNorm hGM]
  have hb : (∫ x, |u x| ∂μ) ≤ C₀ * (∫ x, ‖G x‖ ∂μ) * (volume.real B) ^ (1 / (n : ℝ)) := by
    have e := ENNReal.toReal_mono hfinite hle
    rwa [hval, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀.le,
      hgrad, ← ENNReal.toReal_rpow] at e
  have hbvol : (volume.real B) ^ (1 / (n : ℝ)) = K ^ (1 / (n : ℝ)) * R := by
    rw [real_ball_power a hR, mul_one_div_cancel hn0.ne', Real.rpow_one]
  rw [hbvol] at hb
  change (⨍ x in B, |u x|) ≤ _
  simp only [setAverage_eq, smul_eq_mul]
  have e := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (measureReal_nonneg (μ := volume) (s :=
      B)))
  refine e.trans_eq ?_
  change _ = C₀ * _ * (R * ((volume.real B)⁻¹ * ∫ x, ‖G x‖ ∂μ))
  ring

private theorem comparison_scaling {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < n)
    (a : Fin n → ℝ) {R ν M : ℝ} (hR : 0 < R) (hν : 0 < ν) (hM : 0 ≤ M) :
    let K := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let σ := sStar n p hp hpn
    let r := 1 / (p - 1)
    R * ((volume.real (euclidBall a R : Set (Fin n → ℝ))) ^ (-1 / σ) * (M / ν) ^ r) =
      (K ^ (-1 / σ) * ν⁻¹ ^ r) * (M / R ^ ((n : ℝ) - p)) ^ r := by
  intro K σ r
  have hn : (0 : ℝ) < n := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hexp : 1 + (n : ℝ) * (-1 / σ) = -(((n : ℝ) - p) * r) := by
    dsimp [σ, sStar, r]
    field_simp [hn.ne', hn1, hp1]
    ring
  have hpower : R * R ^ ((n : ℝ) * (-1 / σ)) = R ^ (-(((n : ℝ) - p) * r)) := by
    rw [← hexp, Real.rpow_add hR, Real.rpow_one]
  rw [real_ball_power a hR, Real.div_rpow hM hν.le, Real.div_rpow hM (Real.rpow_nonneg hR.le _),
    ← Real.rpow_mul hR.le, div_eq_mul_inv (M ^ r), div_eq_mul_inv (M ^ r),
    ← Real.inv_rpow hν.le, ← Real.rpow_neg hR.le, ← hpower]
  ring

/-- `lem:comp`: under (L) with `m_{i,j} ≥ 0`, the comparison estimate
`⨍_{B_R} |v_j - h_j| + R (⨍_{B_R} |Dv_j - Dh_j|^s)^{1/s} ≤ c (m_j(B_R) / R^{n-p})^{1/(p-1)}`
between `v_j` and the solution `h_j ∈ v_j + W^{1,p}_0(B_R)` of the homogeneous equation, for every
`1 ≤ s < s*`, with `c = c(n, p, ν, s)`. -/
theorem lem_comp (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν : ℝ) (s : ℝ) (hs : 1 ≤ s)
    (hss : s < sStar n p hp hpn) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∃ c : ℝ, 0 < c ∧
      ∀ (Λ : ℝ) (Q : TopologicalSpace.Opens (Fin n → ℝ))
        (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b) (I : ℕ) (hI : 1 ≤ I)
        (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ),
        SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq →
        (∀ i j, (mSeq i j).neg = 0) →
        ∀ (i : Fin I) (x₀ : Fin n → ℝ) (R : ℝ), 0 < R →
        ∀ (hBQ : {y | len (y - x₀) ≤ R} ⊆ (Q : Set (Fin n → ℝ))) (j : ℕ)
          (Dvj : (Fin n → ℝ) → (Fin n → ℝ)),
          MemSobolevLoc Q p (by linarith) (vSeq i j) Dvj →
        ∀ (h : (Fin n → ℝ) → ℝ) (Dh : (Fin n → ℝ) → (Fin n → ℝ)),
          MemSobolev (euclidBall x₀ R) p (by linarith) h Dh →
          (∃ w ∈ zeroTraceSubspace (euclidBall x₀ R) p,
            w.value =ᵐ[volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))]
              fun x => h x - vSeq i j x) →
          IsLocalWeakSolution (euclidBall x₀ R) p hp hpn b
            (IsCenteredField.mono (fun y (hy : len (y - x₀) < R) => hBQ (le_of_lt hy))
              ⟨ν, Λ, hb⟩) h .eq →
          IntegrableOn (fun x => len (Dvj x - Dh x) ^ s) (euclidBall x₀ R : Set (Fin n → ℝ)) ∧
          (⨍ x in (euclidBall x₀ R : Set (Fin n → ℝ)), |vSeq i j x - h x|) +
              R * (⨍ x in (euclidBall x₀ R : Set (Fin n → ℝ)), len (Dvj x - Dh x) ^ s) ^ (1 / s) ≤
            c * ((mSeq i j).pos.real (Subtype.val ⁻¹' (euclidBall x₀ R : Set (Fin n → ℝ))) /
              R ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) := by
  let : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
  let : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  by_cases hν : 0 < ν
  · have hp1 : 1 < p := one_lt_two.trans hp
    have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
    have h1s : 1 < sStar n p hp hpn := lt_of_le_of_lt hs hss
    let K := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    have hK : 0 < K := ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.2 one_pos)).ne' measure_ball_lt_top.ne
    let D := K ^ (-1 / sStar n p hp hpn) * ν⁻¹ ^ (1 / (p - 1))
    have hD : 0 < D := by dsimp [D]; positivity
    obtain ⟨A, hA, ht⟩ := lem_comp.trunc_test n p hp hpn
    obtain ⟨c₁, hc₁, h₁⟩ := lem_weak.moments n p hp hpn A hA 1 le_rfl h1s
    obtain ⟨cₛ, hcₛ, hₛ⟩ := lem_weak.moments n p hp hpn A hA s hs hss
    obtain ⟨P, hP, hPC⟩ := mean_abs_poincare hn
    refine ⟨(P * c₁ + cₛ) * D, by positivity, ?_⟩
    intro Λ Q b hb I hI mSeq vSeq hL hpos i x₀ R hR hBQ j Dv hDv h Dh hh htr hsol
    let B := euclidBall x₀ R
    let μ := volume.restrict (B : Set (Fin n → ℝ))
    let w := fun x => vSeq i j x - h x
    let G := fun x => Dv x - Dh x
    let M := (mSeq i j).pos.real (Subtype.val ⁻¹' (B : Set (Fin n → ℝ)))
    have hM : 0 ≤ M := measureReal_nonneg
    have hB : (B : Set (Fin n → ℝ)) ⊆ Q := fun y (hy : len (y - x₀) < R) => hBQ hy.le
    have hclB : closure (B : Set (Fin n → ℝ)) ⊆ Q :=
      (closure_minimal (fun y hy => le_of_lt (show len (y - x₀) < R from hy))
        (isClosed_le (continuous_len_sub x₀) continuous_const)).trans hBQ
    have hBb : Bornology.IsBounded (B : Set (Fin n → ℝ)) :=
      Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ R)
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
    have hv : MemSobolev B p hp1.le (vSeq i j) Dv :=
      ⟨hDv.1 B hBb.isCompact_closure hclB, hDv.2.1 B hBb.isCompact_closure hclB,
        hasWeakGradient_restrict hB hDv.2.2 Filter.EventuallyEq.rfl (ae_of_all _ fun _ _ => rfl)⟩
    have hwG : HasWeakGradient B w G := by
      exact (memSobolevLoc_sub hp1.le
        ⟨fun V _ hV => hv.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
          fun V _ hV => hv.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV)
              le_rfl),
          hv.2.2⟩
        ⟨fun V _ hV => hh.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
          fun V _ hV => hh.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV)
              le_rfl),
          hh.2.2⟩).2.2
    have hle : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp1.le
    have hw : MemSobolev B 1 le_rfl w G :=
      ⟨(hv.1.sub hh.1).mono_exponent hle, (hv.2.1.sub hh.2.1).mono_exponent hle, hwG⟩
    have ht' (t : ℝ) (ht0 : 0 < t) :
        ∃ F : (Fin n → ℝ) → (Fin n → ℝ),
          MemSobolev B p hp1.le (fun x => trunc t ht0 (w x - 0)) F ∧
          (∫ x, len (F x) ^ p ∂μ) ≤ t * (M / ν) ∧
          eLpNorm (fun x => trunc t ht0 (w x - 0))
            (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) μ ≤
              ENNReal.ofReal A * eLpNorm (fun x => len (F x)) (ENNReal.ofReal p) μ := by
      obtain ⟨F, hF, _, _, _, ⟨_, _, _, _, _, hleft, hmid, hright⟩, _, hS⟩ :=
        ht ν Λ Q b hb I hI mSeq vSeq hL hpos i x₀ R hR hBQ j Dv hDv h Dh hh htr hsol t ht0
      have hE' : (∫ x, len (F x) ^ p ∂μ) ≤ t * (M / ν) := by
        rw [← mul_div_assoc, le_div_iff₀ hν, mul_comm _ ν]
        exact hleft.trans (hmid.le.trans hright)
      exact ⟨F, by simpa only [sub_zero] using hF, hE', by simpa only [sub_zero] using hS⟩
    obtain ⟨_, h₁B⟩ := h₁ B hBb w G hw 0 (M / ν) (div_nonneg hM hν.le) ht'
    obtain ⟨hInt, hₛB⟩ := hₛ B hBb w G hw 0 (M / ν) (div_nonneg hM hν.le) ht'
    let E := (M / R ^ ((n : ℝ) - p)) ^ (1 / (p - 1))
    have hscale : R * ((volume.real (B : Set (Fin n → ℝ))) ^ (-1 / sStar n p hp hpn) *
        (M / ν) ^ (1 / (p - 1))) = D * E :=
      comparison_scaling hp hpn x₀ hR hν hM
    have hgrad₁ : R * (⨍ x in (B : Set (Fin n → ℝ)), len (G x)) ≤ c₁ * (D * E) := by
      have hfirst := mul_le_mul_of_nonneg_left h₁B hR.le
      simp only [div_one, Real.rpow_one] at hfirst
      refine hfirst.trans_eq ?_
      rw [← hscale]
      ring
    have hgradₛ : R * (⨍ x in (B : Set (Fin n → ℝ)), len (G x) ^ s) ^ (1 / s) ≤ cₛ * (D * E) := by
      refine (mul_le_mul_of_nonneg_left hₛB hR.le).trans_eq ?_
      rw [← hscale]
      ring
    obtain ⟨z, hz, hzv⟩ := htr
    obtain ⟨z₁, hz₁, hz₁v, _⟩ := DMOP.DE1_zeroTrace_lower (s := 1) hBb hp1.le (-z)
      (Submodule.neg_mem _ hz)
    have hwz : z₁.value =ᵐ[μ] w := by
      refine hz₁v.trans ?_
      change ⇑(-z.value) =ᵐ[μ] w
      filter_upwards [Lp.coeFn_neg z.value, hzv] with x hx hxz
      simp only [hx, Pi.neg_apply, hxz, w, neg_sub]
    have hzg : (fun x => WithLp.ofLp (z₁.grad x)) =ᵐ[μ] G := by
      have hG := (memSobolevLoc_of_sobolevSpace le_rfl z₁).2.1
      have e := ae_eq_of_hasWeakGradient
        (hasWeakGradient_congr_ae z₁.2 hwz Filter.EventuallyEq.rfl) hwG
        (locallyIntegrableOn_of_memLpLoc hG)
        (locallyIntegrableOn_of_memLpLoc (hr := le_rfl) (fun V _ hV =>
          hw.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl)))
      rwa [inf_idem] at e
    have hwavg : (⨍ x in (B : Set (Fin n → ℝ)), |w x|) ≤
        P * (R * (⨍ x in (B : Set (Fin n → ℝ)), len (G x))) := by
      have e₁ : (⨍ x, |z₁.value x| ∂μ) = (⨍ x, |w x| ∂μ) :=
        average_congr (hwz.fun_comp abs)
      have e₂ := average_congr (hzg.mono fun x hx => (norm_ofLp_eq_len _).trans (congrArg len hx))
      have e := hPC x₀ R hR ⟨z₁, hz₁⟩
      change (⨍ x, |z₁.value x| ∂μ) ≤ P * (R * (⨍ x, ‖z₁.grad x‖ ∂μ)) at e
      rwa [e₁, e₂] at e
    refine ⟨hInt, ?_⟩
    calc
      _ ≤ P * (c₁ * (D * E)) + cₛ * (D * E) :=
        add_le_add (hwavg.trans (mul_le_mul_of_nonneg_left hgrad₁ hP.le)) hgradₛ
      _ = (P * c₁ + cₛ) * D * E := by ring
  · refine ⟨1, zero_lt_one, ?_⟩
    intro Λ Q b hb
    exact (hν hb.2.1).elim

end PLaplace.Paper

end
