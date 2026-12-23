/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.ZeroCritical
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.Product.Local
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import LeanPool.SolaUnique.Library.Common.Mollification
public import LeanPool.SolaUnique.Library.Common.Potential.LevelEnergy
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls

/-!
# Moser iteration for negative powers

`rpow_neg_mean_le_essInf`: for `2 < p < n`, `κ ≥ 1` and `p₀ > 0` there is `C ≥ 1` (depending on
`n, p, κ, p₀`) such that for every open `Q`, field `b` with `StructureOn Q p ν (κν) b`, ball
`B(x, 2r) ≤ Q`, weak supersolution `v ≥ 0` a.e. in `B(x, 2r)` and `δ > 0`, the `EReal` essential
infimum of `v + δ` on `B(x, r)` is a real `m ≥ δ` and
`(⨍_{B(x, 3r/2)} (v + δ)^(-p₀))^(-1/p₀) ≤ C m`.

Write `V = max v (-δ/2) + δ`. It is `≥ δ/2` everywhere and equals `v + δ`
a.e. in `B(x, 2r)`.
1. Caccioppoli (`Z4_cacc`): test the supersolution with `η^p V^{-a}`, `a = p - 1 + q`, `q > 0`
   (the test for the logarithmic energy estimate with the exponent `1 - p` replaced by `-a`; sign
   extension by mollification
   `PLaplace.integral_dot_signedPower_nonneg`); coercivity, growth and the split Young bound
   `PLaplace.young_negative_power` give
   `∫ η^p |G|^p V^{-(p+q)} ≤ (2pκ/a)^p ∫ V^{-q} |∇η|^p`.
2. One step (`Z4_step`, `Z4_step_real`): the Sobolev inequality for the cut-off jet
   `η V^{-q/p}` (`PLaplace.sobolev_mul`, from `sobolev_zero` and
   `mem_zeroTraceSubspace_of_isCompact`)
   and `q / a ≤ 1` give, with `χ = n / (n - p)`,
   `(∫_{B_{r₁}} V^{-qχ})^{1/(qχ)} ≤ (CS (1 + 2κ) 2M / (r₀ - r₁))^{p/q} (∫_{B_{r₀}} V^{-q})^{1/q}`.
3. Iteration: radii `ρ_j = r + r 2^{-(j+1)}` (from `3r/2` down to `r`), exponents `s_j = p₀ χ^j`,
   normalized moments `Φ_j = (r^{-n} ∫_{B_{ρ_j}} V^{-s_j})^{1/s_j}`; `Z4_rescale` removes the
   radius from the step constant, and `Z4_iterate` sums the exponents `(j+1) χ^{-j}`, so
   `Φ_j ≤ K Φ_0` for all `j`.
4. The infimum: Markov's inequality on `B(x, r) ⊆ B_{ρ_j}` gives
   `|{V ≤ t} ∩ B(x, r)| ≤ r^n (t K Φ_0)^{s_j} → 0` whenever `t K Φ_0 < 1`, so `V > t` a.e. there;
   the infimum is finite since the ball has positive measure, and `≥ δ` since `v ≥ 0`;
   `Φ_0 ≤ 3^{n/p₀} (⨍_{B(x, 3r/2)} (v + δ)^{-p₀})^{1/p₀}` by `|B(x, 3r/2)| ≤ (3r)^n`.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Positive

section Z4Helpers

open Filter Topology Metric
open scoped Convolution ENNReal NNReal

/-! ### Euclidean length, cutoffs and the Sobolev inequality for a cut-off jet -/

/-! ### The Caccioppoli inequality for negative powers -/

/-- Caccioppoli inequality for negative powers: for `q > 0`, `a = p - 1 + q` and `s > 0` with
`p κ s = a / 2`, testing the supersolution with `η^p V^{-a}`, `V = max v (-δ/2) + δ`, gives
`∫_Q η^p |G|^p V^{-(p+q)} ≤ (2 p κ s^(1-p) / a) ∫_Q V^{-q} |∇η|^p`. -/
theorem Z4_cacc {n : ℕ} {p κ q s : ℝ} (hp1 : 1 < p) (hκ0 : 0 < κ) (hq : 0 < q) (hs0 : 0 < s)
    (hps : p * κ * s = (p - 1 + q) / 2) {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hstruct : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ κ * ν * len ξ ^ (p - 1))
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hsup : IsSupersolution Q p b v G)
    (hv0 : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), 0 ≤ v y) {δ : ℝ} (hδ : 0 < δ)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ))) (hη0 : ∀ x, 0 ≤ η x) :
    (∫ x in (Q : Set (Fin n → ℝ)),
        η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q)))) ≤
      2 * p * κ * s ^ (1 - p) / (p - 1 + q) *
        ∫ x in (Q : Set (Fin n → ℝ)), (max (v x) (-(δ / 2)) + δ) ^ (-q) *
          len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
  have hp0 : p ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
  have hpm : 0 < p - 1 := sub_pos.2 hp1
  have ha : 0 < p - 1 + q := by linarith
  obtain ⟨hp1', hvG, hsignG⟩ := hsup
  -- the patch `T = thickening d (tsupport η)`, relatively compact in `Q`
  have hK : IsCompact (tsupport η) := hηc
  obtain ⟨d₀, hd₀, hd₀Q⟩ := hK.exists_thickening_subset_open Q.isOpen hηQ
  have hd : 0 < d₀ / 2 := half_pos hd₀
  have hVQ : closure (thickening (d₀ / 2) (tsupport η)) ⊆ (Q : Set (Fin n → ℝ)) :=
    (closure_thickening_subset_cthickening _ _).trans
      ((cthickening_subset_thickening' hd₀ (half_lt_self hd₀) _).trans hd₀Q)
  have hdQ : thickening (d₀ / 2) (tsupport η) ⊆ (Q : Set (Fin n → ℝ)) :=
    subset_closure.trans hVQ
  have hVc : IsCompact (closure (thickening (d₀ / 2) (tsupport η))) :=
    hK.cthickening.of_isClosed_subset isClosed_closure (closure_thickening_subset_cthickening _ _)
  have hVm : MeasurableSet (thickening (d₀ / 2) (tsupport η)) := isOpen_thickening.measurableSet
  have hKT : tsupport η ⊆ thickening (d₀ / 2) (tsupport η) := self_subset_thickening hd _
  let W : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨thickening (d₀ / 2) (tsupport η), isOpen_thickening⟩
  -- the outer function
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => (max t (-(δ / 2)) + δ) ^ (-(p - 1 + q)) :=
    ⟨_, rfl⟩
  have hFpos : ∀ t, 0 < F t := fun t => by rw [hF]; exact PLaplace.clipped_add_rpow_pos hδ t
  have hFle : ∀ t, F t ≤ (δ / 2) ^ (-(p - 1 + q)) := fun t => by
    rw [hF]
    exact PLaplace.clipped_add_rpow_le (by linarith) hδ t
  have hFv : ∀ t, 0 ≤ t → F t = (t + δ) ^ (-(p - 1 + q)) := fun t ht => by
    subst hF
    simp only [max_eq_left (show -(δ / 2) ≤ t by linarith)]
  have hFd : ∀ t, 0 ≤ t → deriv F t = -(p - 1 + q) * (t + δ) ^ (-(p + q)) := fun t ht => by
    rw [hF, PLaplace.deriv_clipped_add_rpow hδ ht]
    congr 2
    ring
  obtain ⟨KF, hKF⟩ : ∃ K : NNReal, LipschitzWith K F := by
    rw [hF]
    exact PLaplace.exists_lipschitzWith_clipped_add_rpow_of_nonpos (by linarith) hδ
  -- the test `φ = η^p F(v)` and its gradient
  have hw := lipschitz_comp_locJet hp1' hvG hKF
  have hηp := PLaplace.rpow_locJet (Q := Q) hp1' hη hηc
  have hηpc : Continuous fun x => η x ^ p :=
    hη.continuous.rpow_const fun _ => Or.inr (by linarith)
  have hηps : HasCompactSupport fun x => η x ^ p :=
    hηc.comp_left (g := fun t : ℝ => t ^ p) (Real.zero_rpow hp0)
  have bu : ∀ V' : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (V' : Set (Fin n → ℝ))) →
      closure (V' : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      MemLp (fun x => η x ^ p) ⊤ (volume.restrict (V' : Set (Fin n → ℝ))) :=
    fun V' _ _ => (hηpc.memLp_of_hasCompactSupport hηps).restrict _
  have bv : ∀ V' : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (V' : Set (Fin n → ℝ))) →
      closure (V' : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      MemLp (F ∘ v) ⊤ (volume.restrict (V' : Set (Fin n → ℝ))) := fun V' hV' hV'Q =>
    memLp_top_of_bound (hw.1 V' hV' hV'Q).aestronglyMeasurable ((δ / 2) ^ (-(p - 1 + q)))
      (ae_of_all _ fun x => by
        change ‖F (v x)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_pos (hFpos _)]
        exact hFle _)
  obtain ⟨hφjet, -⟩ := bounded_mul_locJet hp1' hηp hw bu bv
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have hφ0 : ∀ x, 0 ≤ η x ^ p * (F ∘ v) x := fun x =>
    mul_nonneg (Real.rpow_nonneg (hη0 x) p) (hFpos (v x)).le
  have hφK : ∀ x, x ∉ tsupport η → η x ^ p * (F ∘ v) x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0, zero_mul]
  have hΦK : ∀ x, x ∉ tsupport η → η x ^ p • (deriv F (v x) • G x) +
      (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1)) = 0 :=
    fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0, Real.zero_rpow hpm.ne']
      simp
  have hφm := PLaplace.memLp_of_restrict hVm (hφjet.1 W hVc hVQ)
    fun x hx => hφK x fun h => hx (hKT h)
  have hΦm := PLaplace.memLp_of_restrict hVm (hφjet.2.1 W hVc hVQ)
    fun x hx => hΦK x fun h => hx (hKT h)
  -- the majorant of the flux
  have hGV : MemLp G (ENNReal.ofReal p) (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    hvG.2.1 W hVc hVQ
  have hlenV : MemLp (fun x => len (G x)) (ENNReal.ofReal p)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    PLaplace.memLp_len hGV
  have hgV : MemLp (fun x => κ * ν * len (G x) ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    have h := hlenV.norm_rpow_div (ENNReal.ofReal (p - 1))
    have e1 : (fun x => ‖len (G x)‖ ^ (ENNReal.ofReal (p - 1)).toReal) =
        fun x => len (G x) ^ (p - 1) := by
      funext x
      rw [ENNReal.toReal_ofReal hpm.le, Real.norm_of_nonneg (PLaplace.len_nonneg _)]
    rw [e1, ← ENNReal.ofReal_div_of_pos hpm] at h
    exact h.const_mul (κ * ν)
  have hg : MemLp ((thickening (d₀ / 2) (tsupport η)).indicator
      fun x => κ * ν * len (G x) ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) volume :=
    (memLp_indicator_iff_restrict hVm.nullMeasurableSet).2 hgV
  have hβ : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))),
      x ∈ thickening (d₀ / 2) (tsupport η) → len (b x (G x)) ≤
        (thickening (d₀ / 2) (tsupport η)).indicator
          (fun x => κ * ν * len (G x) ^ (p - 1)) x := by
    filter_upwards [hstruct] with x hx hxV
    rw [Set.indicator_of_mem hxV]
    exact (hx (G x)).2
  -- the sign of the pairing against the gradient of the test
  have hsg := PLaplace.integral_dot_signedPower_nonneg hp1 hK hd hdQ hφ0 hφK hΦK hφjet.2.2
      (hφm.locallyIntegrable hP1) hΦm hg
    hβ hsignG
  -- the two pieces of the pairing
  obtain ⟨J1, hJ1⟩ : ∃ J1 : (Fin n → ℝ) → ℝ,
      J1 = fun x => η x ^ p * (-deriv F (v x)) * dot (b x (G x)) (G x) := ⟨_, rfl⟩
  obtain ⟨J2, hJ2⟩ : ∃ J2 : (Fin n → ℝ) → ℝ, J2 = fun x => η x ^ (p - 1) * F (v x) *
      dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1)) := ⟨_, rfl⟩
  have hJ1x : ∀ x, J1 x = η x ^ p * (-deriv F (v x)) * dot (b x (G x)) (G x) := fun x => by
    rw [hJ1]
  have hJ2x : ∀ x, J2 x = η x ^ (p - 1) * F (v x) *
      dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1)) := fun x => by
    rw [hJ2]
  have hexp : ∀ x, dot (b x (G x)) (η x ^ p • (deriv F (v x) • G x) +
      (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) =
      -J1 x + p * J2 x := fun x => by
    rw [PLaplace.dot_expand, hJ1x, hJ2x, Function.comp_apply]
    ring
  have hSK : ∀ x, x ∉ tsupport η → dot (b x (G x)) (η x ^ p • (deriv F (v x) • G x) +
      (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) = 0 :=
    fun x hx => by
      rw [hΦK x hx]
      simp [dot]
  -- move to the patch
  have hS_int : Integrable (fun x => dot (b x (G x)) (η x ^ p • (deriv F (v x) • G x) +
      (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    IntegrableOn.mono_set hsg.1 hdQ
  have hSμ : 0 ≤ ∫ x in thickening (d₀ / 2) (tsupport η), dot (b x (G x))
      (η x ^ p • (deriv F (v x) • G x) +
        (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hdQ
      (fun x hx => hSK x fun h => hx.2 (hKT h))]
    exact hsg.2
  have hDη_int : Integrable (fun x => dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1)))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    IntegrableOn.mono_set (hsignG η hη hηc hηQ hη0).1 hdQ
  have hηp1c : Continuous fun x => η x ^ (p - 1) :=
    hη.continuous.rpow_const fun _ => Or.inr hpm.le
  have hηp1s : HasCompactSupport fun x => η x ^ (p - 1) :=
    hηc.comp_left (g := fun t : ℝ => t ^ (p - 1)) (Real.zero_rpow hpm.ne')
  obtain ⟨C1, hC1⟩ := hηp1c.bounded_above_of_compact_support hηp1s
  have hJ2int : Integrable J2 (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    rw [hJ2]
    refine hDη_int.bdd_mul (c := C1 * (δ / 2) ^ (-(p - 1 + q)))
      (hηp1c.aestronglyMeasurable.mul (hw.1 W hVc hVQ).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    refine mul_le_mul (hC1 x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC1 x))
    rw [Real.norm_eq_abs, abs_of_pos (hFpos _)]
    exact hFle _
  have hJ1int : Integrable J1 (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    have e : J1 = fun x => p * J2 x - dot (b x (G x)) (η x ^ p • (deriv F (v x) • G x) +
        (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) := by
      funext x
      rw [hexp x]
      ring
    rw [e]
    exact (hJ2int.const_mul p).sub hS_int
  have hSeq : ∫ x in thickening (d₀ / 2) (tsupport η), dot (b x (G x))
      (η x ^ p • (deriv F (v x) • G x) +
        (F ∘ v) x • ((p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) =
      -(∫ x in thickening (d₀ / 2) (tsupport η), J1 x) +
        p * ∫ x in thickening (d₀ / 2) (tsupport η), J2 x := by
    calc _ = ∫ x in thickening (d₀ / 2) (tsupport η), (-J1 x + p * J2 x) :=
          integral_congr_ae (ae_of_all _ hexp)
      _ = (∫ x in thickening (d₀ / 2) (tsupport η), -J1 x) +
            ∫ x in thickening (d₀ / 2) (tsupport η), p * J2 x :=
          integral_add hJ1int.neg (hJ2int.const_mul p)
      _ = _ := by rw [integral_neg, integral_const_mul]
  -- pointwise bounds on the patch
  have hv0T : ∀ᵐ x ∂(volume.restrict (thickening (d₀ / 2) (tsupport η))), 0 ≤ v x :=
    ae_restrict_of_ae_restrict_of_subset hdQ hv0
  have hstT := ae_restrict_of_ae_restrict_of_subset hdQ hstruct
  have hlow : ∀ᵐ x ∂(volume.restrict (thickening (d₀ / 2) (tsupport η))),
      0 ≤ η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q))) ∧
        (p - 1 + q) * ν *
          (η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q)))) ≤ J1 x := by
    filter_upwards [hv0T, hstT] with x hvx hx
    have hU : 0 < v x + δ := by linarith
    have hl0 := PLaplace.len_nonneg (G x)
    have hVx : max (v x) (-(δ / 2)) + δ = v x + δ := by
      rw [max_eq_left (by linarith)]
    rw [hVx]
    refine ⟨mul_nonneg (Real.rpow_nonneg (hη0 x) p)
      (mul_nonneg (Real.rpow_nonneg hl0 p) (Real.rpow_nonneg hU.le _)), ?_⟩
    rw [hJ1x x, hFd _ hvx]
    have hA : 0 ≤ (p - 1 + q) * η x ^ p * (v x + δ) ^ (-(p + q)) :=
      mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (hη0 x) p)) (Real.rpow_nonneg hU.le _)
    calc (p - 1 + q) * ν * (η x ^ p * (len (G x) ^ p * (v x + δ) ^ (-(p + q))))
        = ((p - 1 + q) * η x ^ p * (v x + δ) ^ (-(p + q))) * (ν * len (G x) ^ p) := by ring
      _ ≤ ((p - 1 + q) * η x ^ p * (v x + δ) ^ (-(p + q))) * dot (b x (G x)) (G x) :=
          mul_le_mul_of_nonneg_left (hx (G x)).1 hA
      _ = η x ^ p * -(-(p - 1 + q) * (v x + δ) ^ (-(p + q))) * dot (b x (G x)) (G x) := by ring
  have hup : ∀ᵐ x ∂(volume.restrict (thickening (d₀ / 2) (tsupport η))),
      J2 x ≤ κ * ν * s *
          (η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q)))) +
        κ * ν * s ^ (1 - p) * ((max (v x) (-(δ / 2)) + δ) ^ (-q) *
          len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) := by
    filter_upwards [hv0T, hstT] with x hvx hx
    have hU : 0 < v x + δ := by linarith
    have hl0 := PLaplace.len_nonneg (G x)
    have hD0 := PLaplace.len_nonneg (fun i => fderiv ℝ η x (Pi.single i 1))
    have hVx : max (v x) (-(δ / 2)) + δ = v x + δ := by
      rw [max_eq_left (by linarith)]
    have hm0 : 0 ≤ η x ^ (p - 1) * (v x + δ) ^ (-(p - 1 + q)) :=
      mul_nonneg (Real.rpow_nonneg (hη0 x) _) (Real.rpow_nonneg hU.le _)
    have hκν : 0 ≤ κ * ν := mul_nonneg hκ0.le hν.le
    rw [hJ2x x, hFv _ hvx, hVx]
    calc η x ^ (p - 1) * (v x + δ) ^ (-(p - 1 + q)) *
          dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1))
        ≤ η x ^ (p - 1) * (v x + δ) ^ (-(p - 1 + q)) *
          (len (b x (G x)) * len (fun i => fderiv ℝ η x (Pi.single i 1))) :=
          mul_le_mul_of_nonneg_left (PLaplace.dot_le _ _) hm0
      _ ≤ η x ^ (p - 1) * (v x + δ) ^ (-(p - 1 + q)) *
          (κ * ν * len (G x) ^ (p - 1) * len (fun i => fderiv ℝ η x (Pi.single i 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hx (G x)).2 hD0) hm0
      _ = κ * ν * (η x ^ (p - 1) * (v x + δ) ^ (-(p - 1 + q)) *
          (len (G x) ^ (p - 1) * len (fun i => fderiv ℝ η x (Pi.single i 1)))) := by ring
      _ ≤ κ * ν * (s * (η x ^ p * (len (G x) ^ p * (v x + δ) ^ (-(p + q)))) +
          s ^ (1 - p) * ((v x + δ) ^ (-q) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p)) :=
          mul_le_mul_of_nonneg_left (PLaplace.young_negative_power hp1 hs0 (hη0 x) hl0 hD0 hU) hκν
      _ = _ := by ring
  -- integrability of the two sides
  have hvm : AEMeasurable v (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    (hvG.1 W hVc hVQ).aestronglyMeasurable.aemeasurable
  have hVfm : AEMeasurable (fun x => max (v x) (-(δ / 2)) + δ)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    (hvm.max aemeasurable_const).add_const δ
  have he_meas : AEStronglyMeasurable
      (fun x => η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q))))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    ((hη.continuous.measurable.pow_const p).aemeasurable.mul
      ((hlenV.aestronglyMeasurable.aemeasurable.pow_const p).mul
        (hVfm.pow_const _))).aestronglyMeasurable
  have he_int : Integrable
      (fun x => η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q))))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    refine (hJ1int.div_const ((p - 1 + q) * ν)).mono' he_meas ?_
    filter_upwards [hlow] with x hx
    rw [Real.norm_of_nonneg hx.1, le_div_iff₀ (mul_pos ha hν)]
    linarith [hx.2]
  have hB_cont : Continuous fun x => len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p :=
    (PLaplace.continuous_len.comp (continuous_pi fun i =>
      (hη.continuous_fderiv (by simp)).clm_apply continuous_const)).rpow_const
      fun _ => Or.inr (by linarith)
  have hB_supp : HasCompactSupport fun x => len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    refine (hηc.fderiv ℝ).mono fun x hx h0 => hx ?_
    simp [h0, len, dot, Real.zero_rpow hp0]
  have hB_int0 : Integrable (fun x => len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    (hB_cont.integrable_of_hasCompactSupport hB_supp).integrableOn
  have hB_int : Integrable (fun x => (max (v x) (-(δ / 2)) + δ) ^ (-q) *
      len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    hB_int0.bdd_mul (c := (δ / 2) ^ (-q)) (hVfm.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (PLaplace.clipped_add_pos hδ (v x)).le _)]
        exact PLaplace.clipped_add_rpow_le (by linarith) hδ (v x))
  -- the integral inequalities
  have h1 : (p - 1 + q) * ν * ∫ x in thickening (d₀ / 2) (tsupport η),
      η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q))) ≤
      ∫ x in thickening (d₀ / 2) (tsupport η), J1 x := by
    rw [← integral_const_mul]
    exact integral_mono_ae (he_int.const_mul _) hJ1int (hlow.mono fun x hx => hx.2)
  have h2 : (∫ x in thickening (d₀ / 2) (tsupport η), J1 x) ≤
      p * ∫ x in thickening (d₀ / 2) (tsupport η), J2 x := by
    linarith [hSμ, hSeq]
  have h3 : (∫ x in thickening (d₀ / 2) (tsupport η), J2 x) ≤
      κ * ν * s * (∫ x in thickening (d₀ / 2) (tsupport η),
        η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q)))) +
      κ * ν * s ^ (1 - p) * ∫ x in thickening (d₀ / 2) (tsupport η),
        (max (v x) (-(δ / 2)) + δ) ^ (-q) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (he_int.const_mul _) (hB_int.const_mul _)]
    exact integral_mono_ae hJ2int ((he_int.const_mul _).add (hB_int.const_mul _)) hup
  -- back to `Q`
  have hXQ : (∫ x in (Q : Set (Fin n → ℝ)),
        η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q)))) =
      ∫ x in thickening (d₀ / 2) (tsupport η),
        η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q))) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hdQ
      fun x hx => ?_
    change η x ^ p * _ = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKT h), Real.zero_rpow hp0, zero_mul]
  have hYQ : (∫ x in (Q : Set (Fin n → ℝ)), (max (v x) (-(δ / 2)) + δ) ^ (-q) *
        len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) =
      ∫ x in thickening (d₀ / 2) (tsupport η), (max (v x) (-(δ / 2)) + δ) ^ (-q) *
        len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hdQ
      fun x hx => ?_
    have h0 : fderiv ℝ η x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKT (tsupport_fderiv_subset ℝ h))
    change (max (v x) (-(δ / 2)) + δ) ^ (-q) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p = 0
    simp [h0, len, dot, Real.zero_rpow hp0]
  rw [hXQ, hYQ]
  -- absorb
  have h4 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith)))
  set X := ∫ x in thickening (d₀ / 2) (tsupport η),
    η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q))) with hXdef
  set Y := ∫ x in thickening (d₀ / 2) (tsupport η), (max (v x) (-(δ / 2)) + δ) ^ (-q) *
    len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p with hYdef
  have h5 : p * (κ * ν * s * X + κ * ν * s ^ (1 - p) * Y) =
      (p * κ * s) * ν * X + p * κ * ν * s ^ (1 - p) * Y := by ring
  rw [h5, hps] at h4
  have h6 : ν * ((p - 1 + q) * X) ≤ ν * (2 * p * κ * s ^ (1 - p) * Y) := by
    linarith
  have h7 := le_of_mul_le_mul_left h6 hν
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

/-! ### One step of the iteration -/

/-- One reverse Hölder step for negative powers between the radii `r₁ < r₀`: with a cutoff `η`
between `B_{r₁}` and `B_{(r₀ + r₁)/2}` and `w = V^{-q/p}`, `V = max v (-δ/2) + δ`, the Sobolev
inequality for `η w`, the Caccioppoli inequality `Z4_cacc` and `q ≤ p - 1 + q` give
`‖V^{-q/p}‖_{L^{p*}(B_{r₁})} ≤ CS (1 + 2κ) (2M / (r₀ - r₁)) ‖V^{-q/p}‖_{Lᵖ(B_{r₀})}`. -/
theorem Z4_step {n : ℕ} {p κ : ℝ} (hp1 : 1 < p) (hκ0 : 0 < κ) {CS M : ℝ}
    (hCS : 0 < CS) (hM : 0 < M) {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hS : ∀ (w : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q p hp1.le w H →
      ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) →
        eLpNorm (fun x => η x * w x) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
            (volume.restrict (Q : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal CS * eLpNorm
            (fun x => len (η x • H x + w x • fun i => fderiv ℝ η x (Pi.single i 1)))
            (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))))
    (hcut : ∀ (x : Fin n → ℝ) (r R : ℝ), 0 ≤ r → r < R →
      ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {y | len (y - x) ≤ R} ∧ (∀ y, 0 ≤ η y) ∧ (∀ y, η y ≤ 1) ∧
        (∀ y, len (y - x) ≤ r → η y = 1) ∧
        ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ M / (R - r))
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hstruct : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ κ * ν * len ξ ^ (p - 1))
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hsup : IsSupersolution Q p b v G)
    (hv0 : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), 0 ≤ v y) {δ : ℝ} (hδ : 0 < δ)
    {q : ℝ} (hq : 0 < q) {x : Fin n → ℝ} {r1 r0 : ℝ} (hr1 : 0 < r1) (hr : r1 < r0)
    (hQ : {y : Fin n → ℝ | len (y - x) ≤ r0} ⊆ (Q : Set (Fin n → ℝ))) :
    eLpNorm (fun y => (max (v y) (-(δ / 2)) + δ) ^ (-(q / p)))
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict (euclidBall x r1 : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (CS * (1 + 2 * κ) * (2 * M / (r0 - r1))) *
        eLpNorm (fun y => (max (v y) (-(δ / 2)) + δ) ^ (-(q / p))) (ENNReal.ofReal p)
          (volume.restrict (euclidBall x r0 : Set (Fin n → ℝ))) := by
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p - 1 := sub_pos.2 hp1
  have ha : 0 < p - 1 + q := by linarith
  have hqp : 0 < q / p := div_pos hq hp0
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1.le
  obtain ⟨hp1', hvG, -⟩ := id hsup
  set B1 : Set (Fin n → ℝ) := (euclidBall x r1 : Set (Fin n → ℝ)) with hB1
  set B0 : Set (Fin n → ℝ) := (euclidBall x r0 : Set (Fin n → ℝ)) with hB0
  have hB1m : MeasurableSet B1 := (euclidBall x r1).isOpen.measurableSet
  have hB0m : MeasurableSet B0 := (euclidBall x r0).isOpen.measurableSet
  have hB1B0 : B1 ⊆ B0 := fun y hy =>
    PLaplace.mem_euclidBall_iff.2 (lt_trans (PLaplace.mem_euclidBall_iff.1 hy) hr)
  have hB0CB : B0 ⊆ {y : Fin n → ℝ | len (y - x) ≤ r0} := fun y hy =>
    le_of_lt (PLaplace.mem_euclidBall_iff.1 hy)
  have hB1Q : B1 ⊆ (Q : Set (Fin n → ℝ)) := (hB1B0.trans hB0CB).trans hQ
  -- the cutoff
  obtain ⟨η, hη, hηc, hηs, hη0, hη1, hηone, hDη⟩ :=
    hcut x r1 ((r0 + r1) / 2) hr1.le (by linarith)
  have hRL : M / ((r0 + r1) / 2 - r1) = 2 * M / (r0 - r1) := by
    rw [show (r0 + r1) / 2 - r1 = (r0 - r1) / 2 by ring]
    field_simp
  rw [hRL] at hDη
  set L := 2 * M / (r0 - r1) with hL
  have hL0 : 0 ≤ L := div_nonneg (by linarith) (by linarith)
  have hηB0 : tsupport η ⊆ B0 := hηs.trans fun y hy =>
    PLaplace.mem_euclidBall_iff.2 (lt_of_le_of_lt hy (by linarith))
  have hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ)) := hηB0.trans (hB0CB.trans hQ)
  have hK : IsCompact (tsupport η) := hηc.isCompact
  have hKm : MeasurableSet (tsupport η) := hK.measurableSet
  have hηB1 : ∀ y ∈ B1, η y = 1 := fun y hy => hηone y (le_of_lt (PLaplace.mem_euclidBall_iff.1 hy))
  set Dη : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => fderiv ℝ η y (Pi.single i 1) with hDηdef
  have hDηK : ∀ y, y ∉ tsupport η → Dη y = 0 := fun y hy => by
    have : y ∉ tsupport (fderiv ℝ η) := fun h => hy (tsupport_fderiv_subset ℝ h)
    funext i
    simp [hDηdef, image_eq_zero_of_notMem_tsupport this]
  have hDηc : Continuous Dη :=
    continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  -- the outer function and the jet `H ∘ v`
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun t => (max t (-(δ / 2)) + δ) ^ (-(q / p)) := ⟨_, rfl⟩
  have hHpos : ∀ t, 0 < H t := fun t => by rw [hH]; exact PLaplace.clipped_add_rpow_pos hδ t
  have hHd : ∀ t, 0 ≤ t → deriv H t = -(q / p) * (t + δ) ^ (-(q / p) - 1) := fun t ht => by
    rw [hH]
    exact PLaplace.deriv_clipped_add_rpow hδ ht
  obtain ⟨KH, hKH⟩ : ∃ K : NNReal, LipschitzWith K H := by
    rw [hH]
    exact PLaplace.exists_lipschitzWith_clipped_add_rpow_of_nonpos (by linarith) hδ
  have hHv : (H ∘ v) = fun y => (max (v y) (-(δ / 2)) + δ) ^ (-(q / p)) := by
    subst hH
    rfl
  have hw := lipschitz_comp_locJet hp1' hvG hKH
  have hSN := hS (H ∘ v) (fun y => deriv H (v y) • G y) hw η hη hηc hηQ
  -- the pieces of the gradient of `η (H ∘ v)`
  set X : (Fin n → ℝ) → ℝ := fun y => η y * len (deriv H (v y) • G y) with hX
  set Y : (Fin n → ℝ) → ℝ := fun y => H (v y) * len (Dη y) with hY
  have hX0 : ∀ y, 0 ≤ X y := fun y => mul_nonneg (hη0 y) (PLaplace.len_nonneg _)
  have hY0 : ∀ y, 0 ≤ Y y := fun y => mul_nonneg (hHpos _).le (PLaplace.len_nonneg _)
  have hgK : MemLp (fun y => deriv H (v y) • G y) (ENNReal.ofReal p)
      (volume.restrict (tsupport η)) :=
    PLaplace.memLp_of_isCompact hw.2.1 hK hηQ
  have hHvK : MemLp (H ∘ v) (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    PLaplace.memLp_of_isCompact hw.1 hK hηQ
  have hXQ : MemLp X (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine PLaplace.memLp_of_vanish _ hKm ?_ fun y hy => by
      simp only [hX]
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    refine (PLaplace.memLp_len hgK).mono'
      (hη.continuous.aestronglyMeasurable.mul (PLaplace.memLp_len hgK).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hX0 y)]
    exact mul_le_of_le_one_left (PLaplace.len_nonneg _) (hη1 y)
  have hYm : AEStronglyMeasurable Y volume := by
    refine PLaplace.aestronglyMeasurable_of_vanish hKm
      (hHvK.aestronglyMeasurable.mul (PLaplace.continuous_len.comp hDηc).aestronglyMeasurable)
      fun y hy => ?_
    simp only [hY]
    rw [hDηK y hy, PLaplace.len_zero, mul_zero]
  have hYQ : MemLp Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine PLaplace.memLp_of_vanish _ hKm ?_ fun y hy => by
      simp only [hY]
      rw [hDηK y hy, PLaplace.len_zero, mul_zero]
    refine (hHvK.const_mul L).mono' hYm.restrict (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hY0 y)]
    calc H (v y) * len (Dη y) ≤ H (v y) * L := mul_le_mul_of_nonneg_left (hDη y) (hHpos _).le
      _ = L * (H ∘ v) y := by rw [Function.comp_apply, mul_comm]
  -- the Caccioppoli bound in `Lᵖ` form
  have hpk : 0 < 2 * p * κ := by positivity
  have hs0 : 0 < (p - 1 + q) / (2 * p * κ) := div_pos ha hpk
  have hps : p * κ * ((p - 1 + q) / (2 * p * κ)) = (p - 1 + q) / 2 := by
    rw [mul_div_assoc', div_eq_div_iff hpk.ne' two_ne_zero]
    ring
  have hC := Z4_cacc hp1 hκ0 hq hs0 hps hν hstruct hsup hv0 hδ hη hηc hηQ hη0
  have hcpos : 0 < 2 * p * κ / (p - 1 + q) := div_pos hpk ha
  have hcst : 2 * p * κ * ((p - 1 + q) / (2 * p * κ)) ^ (1 - p) / (p - 1 + q) =
      (2 * p * κ / (p - 1 + q)) ^ p := by
    have e1 : ((p - 1 + q) / (2 * p * κ)) ^ (1 - p) = (2 * p * κ / (p - 1 + q)) ^ (p - 1) := by
      rw [show (p - 1 + q) / (2 * p * κ) = (2 * p * κ / (p - 1 + q))⁻¹ from (inv_div _ _).symm,
        Real.inv_rpow hcpos.le, ← Real.rpow_neg hcpos.le, neg_sub]
    calc 2 * p * κ * ((p - 1 + q) / (2 * p * κ)) ^ (1 - p) / (p - 1 + q)
        = (2 * p * κ / (p - 1 + q)) * (2 * p * κ / (p - 1 + q)) ^ (p - 1) := by
          rw [e1]
          ring
      _ = (2 * p * κ / (p - 1 + q)) ^ ((1 : ℝ) + (p - 1)) := by
          rw [Real.rpow_add hcpos, Real.rpow_one]
      _ = _ := by
          congr 1
          ring
  rw [hcst] at hC
  have hXpt : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), X y ^ p =
      (q / p) ^ p * (η y ^ p * (len (G y) ^ p * (max (v y) (-(δ / 2)) + δ) ^ (-(p + q)))) := by
    filter_upwards [hv0] with y hvy
    have hU : 0 < v y + δ := by linarith
    have hVx : max (v y) (-(δ / 2)) + δ = v y + δ := by rw [max_eq_left (by linarith)]
    simp only [hX]
    rw [PLaplace.len_smul, hHd _ hvy, hVx, abs_mul, abs_neg, abs_of_pos hqp,
      abs_of_pos (Real.rpow_pos_of_pos hU _),
      Real.mul_rpow (hη0 y) (mul_nonneg (mul_nonneg hqp.le (Real.rpow_nonneg hU.le _))
        (PLaplace.len_nonneg _)),
      Real.mul_rpow (mul_nonneg hqp.le (Real.rpow_nonneg hU.le _)) (PLaplace.len_nonneg _),
      Real.mul_rpow hqp.le (Real.rpow_nonneg hU.le _), ← Real.rpow_mul hU.le]
    have e : (-(q / p) - 1) * p = -(p + q) := by
      rw [sub_mul, neg_mul, div_mul_cancel₀ _ hp0.ne']
      ring
    rw [e]
    ring
  have hYpt : ∀ y, Y y ^ p = (max (v y) (-(δ / 2)) + δ) ^ (-q) *
      len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p := by
    intro y
    simp only [hY, hH]
    rw [Real.mul_rpow (Real.rpow_nonneg (PLaplace.clipped_add_pos hδ (v y)).le _)
        (PLaplace.len_nonneg _),
      ← Real.rpow_mul (PLaplace.clipped_add_pos hδ (v y)).le, neg_mul, div_mul_cancel₀ _ hp0.ne']
  have hle : q / p * (2 * p * κ / (p - 1 + q)) ≤ 2 * κ := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hp0 ha)]
    nlinarith [mul_pos (mul_pos hp0 hκ0) hpm]
  have hXint : (∫ y in (Q : Set (Fin n → ℝ)), X y ^ p) ≤
      (2 * κ) ^ p * ∫ y in (Q : Set (Fin n → ℝ)), Y y ^ p := by
    have hYe : (∫ y in (Q : Set (Fin n → ℝ)), Y y ^ p) =
        ∫ y in (Q : Set (Fin n → ℝ)), (max (v y) (-(δ / 2)) + δ) ^ (-q) *
          len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p :=
      integral_congr_ae (ae_of_all _ hYpt)
    have hI : 0 ≤ ∫ y in (Q : Set (Fin n → ℝ)), (max (v y) (-(δ / 2)) + δ) ^ (-q) *
          len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p :=
      integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (PLaplace.clipped_add_pos hδ (v
          y)).le _)
        (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
    rw [integral_congr_ae hXpt, integral_const_mul, hYe]
    calc (q / p) ^ p * ∫ y in (Q : Set (Fin n → ℝ)),
          η y ^ p * (len (G y) ^ p * (max (v y) (-(δ / 2)) + δ) ^ (-(p + q)))
        ≤ (q / p) ^ p * ((2 * p * κ / (p - 1 + q)) ^ p * ∫ y in (Q : Set (Fin n → ℝ)),
          (max (v y) (-(δ / 2)) + δ) ^ (-q) * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) :=
          mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hqp.le _)
      _ = (q / p * (2 * p * κ / (p - 1 + q))) ^ p * ∫ y in (Q : Set (Fin n → ℝ)),
          (max (v y) (-(δ / 2)) + δ) ^ (-q) * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p := by
          rw [Real.mul_rpow hqp.le hcpos.le]
          ring
      _ ≤ (2 * κ) ^ p * ∫ y in (Q : Set (Fin n → ℝ)),
          (max (v y) (-(δ / 2)) + δ) ^ (-q) * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (mul_nonneg hqp.le hcpos.le) hle hp0.le) hI
  have hXY : eLpNorm X (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (2 * κ) * eLpNorm Y (ENNReal.ofReal p)
        (volume.restrict (Q : Set (Fin n → ℝ))) := by
    have hI : 0 ≤ ∫ y in (Q : Set (Fin n → ℝ)), Y y ^ p :=
      integral_nonneg fun y => Real.rpow_nonneg (hY0 y) _
    rw [PLaplace.eLpNorm_eq_integral hp0 hXQ hX0, PLaplace.eLpNorm_eq_integral hp0 hYQ hY0,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∫ y in (Q : Set (Fin n → ℝ)), X y ^ p) ^ (1 / p)
        ≤ ((2 * κ) ^ p * ∫ y in (Q : Set (Fin n → ℝ)), Y y ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun y => Real.rpow_nonneg (hX0 y) _) hXint
            (by positivity)
      _ = 2 * κ * (∫ y in (Q : Set (Fin n → ℝ)), Y y ^ p) ^ (1 / p) := by
          rw [Real.mul_rpow (by positivity) hI, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hYB : eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal L * eLpNorm (H ∘ v) (ENNReal.ofReal p) (volume.restrict B0) := by
    calc eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ)))
        ≤ eLpNorm Y (ENNReal.ofReal p) volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (L • B0.indicator (H ∘ v)) (ENNReal.ofReal p) volume := by
          refine eLpNorm_mono hYm fun y => ?_
          by_cases hy : y ∈ B0
          · rw [Pi.smul_apply, Set.indicator_of_mem hy, smul_eq_mul, Function.comp_apply,
              Real.norm_of_nonneg (hY0 y), Real.norm_of_nonneg (mul_nonneg hL0 (hHpos _).le)]
            calc H (v y) * len (Dη y) ≤ H (v y) * L :=
                  mul_le_mul_of_nonneg_left (hDη y) (hHpos _).le
              _ = L * H (v y) := mul_comm _ _
          · have hyK : y ∉ tsupport η := fun h => hy (hηB0 h)
            have : Y y = 0 := by
              simp only [hY]
              rw [hDηK y hyK, PLaplace.len_zero, mul_zero]
            rw [this, norm_zero]
            exact norm_nonneg _
      _ = ENNReal.ofReal L * eLpNorm (H ∘ v) (ENNReal.ofReal p) (volume.restrict B0) := by
          rw [eLpNorm_const_smul, eLpNorm_indicator_eq_eLpNorm_restrict hB0m.nullMeasurableSet,
            Real.eNorm_eq_ofReal hL0]
  -- the gradient of `η (H ∘ v)`
  have hgm : AEStronglyMeasurable
      (fun y => len (η y • (deriv H (v y) • G y) + (H ∘ v) y • Dη y))
      (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine (PLaplace.aestronglyMeasurable_of_vanish hKm
        (PLaplace.continuous_len.comp_aestronglyMeasurable
      ((hη.continuous.aestronglyMeasurable.smul hgK.aestronglyMeasurable).add
        (hHvK.aestronglyMeasurable.smul hDηc.aestronglyMeasurable))) fun y hy => ?_).restrict
    change len (η y • (deriv H (v y) • G y) + (H ∘ v) y • Dη y) = 0
    rw [image_eq_zero_of_notMem_tsupport hy, hDηK y hy]
    simp [PLaplace.len_zero]
  have hgrad : eLpNorm (fun y => len (η y • (deriv H (v y) • G y) + (H ∘ v) y • Dη y))
      (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) ≤
      (ENNReal.ofReal (2 * κ) + 1) *
        (ENNReal.ofReal L * eLpNorm (H ∘ v) (ENNReal.ofReal p) (volume.restrict B0)) := by
    have hpt : ∀ y, ‖len (η y • (deriv H (v y) • G y) + (H ∘ v) y • Dη y)‖ ≤ ‖(X + Y) y‖ := by
      intro y
      rw [Real.norm_of_nonneg (PLaplace.len_nonneg _), Pi.add_apply,
        Real.norm_of_nonneg (add_nonneg (hX0 y) (hY0 y))]
      refine (PLaplace.len_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
      · rw [PLaplace.len_smul, abs_of_nonneg (hη0 y)]
      · rw [PLaplace.len_smul, Function.comp_apply, abs_of_pos (hHpos _)]
    calc eLpNorm (fun y => len (η y • (deriv H (v y) • G y) + (H ∘ v) y • Dη y))
          (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ)))
        ≤ eLpNorm (X + Y) (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) :=
          eLpNorm_mono hgm hpt
      _ ≤ eLpNorm X (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) +
          eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) :=
          eLpNorm_add_le hP1
      _ ≤ ENNReal.ofReal (2 * κ) *
            eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) +
          eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) :=
          add_le_add hXY le_rfl
      _ = (ENNReal.ofReal (2 * κ) + 1) *
            eLpNorm Y (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by ring
      _ ≤ (ENNReal.ofReal (2 * κ) + 1) *
            (ENNReal.ofReal L * eLpNorm (H ∘ v) (ENNReal.ofReal p) (volume.restrict B0)) :=
          mul_le_mul_of_nonneg_left hYB zero_le
  -- the left side
  have hleft : eLpNorm (fun y => (max (v y) (-(δ / 2)) + δ) ^ (-(q / p)))
      (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict B1) ≤
      eLpNorm (fun y => η y * (H ∘ v) y) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict (Q : Set (Fin n → ℝ))) := by
    have e1 : eLpNorm (fun y => (max (v y) (-(δ / 2)) + δ) ^ (-(q / p)))
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict B1) =
        eLpNorm (fun y => η y * (H ∘ v) y) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (volume.restrict B1) :=
      eLpNorm_congr_ae (ae_restrict_of_forall_mem hB1m fun y hy => by
        change _ = η y * (H ∘ v) y
        rw [hηB1 y hy, one_mul, hHv])
    rw [e1]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hB1Q le_rfl)
  have h2κ : 0 ≤ 2 * κ := by linarith
  have h12κ : 0 ≤ 1 + 2 * κ := by linarith
  have hCκ : 0 ≤ CS * (1 + 2 * κ) := mul_nonneg hCS.le h12κ
  have e : ENNReal.ofReal (CS * (1 + 2 * κ) * L) =
      ENNReal.ofReal CS * ((ENNReal.ofReal (2 * κ) + 1) * ENNReal.ofReal L) := by
    rw [ENNReal.ofReal_mul hCκ, ENNReal.ofReal_mul hCS.le, ENNReal.ofReal_add zero_le_one h2κ,
      ENNReal.ofReal_one]
    ring
  calc eLpNorm (fun y => (max (v y) (-(δ / 2)) + δ) ^ (-(q / p)))
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict B1)
      ≤ eLpNorm (fun y => η y * (H ∘ v) y) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict (Q : Set (Fin n → ℝ))) := hleft
    _ ≤ ENNReal.ofReal CS * eLpNorm
          (fun y => len (η y • (deriv H (v y) • G y) + (H ∘ v) y • Dη y))
          (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := hSN
    _ ≤ ENNReal.ofReal CS * ((ENNReal.ofReal (2 * κ) + 1) *
          (ENNReal.ofReal L * eLpNorm (H ∘ v) (ENNReal.ofReal p) (volume.restrict B0))) :=
        mul_le_mul_of_nonneg_left hgrad zero_le
    _ = ENNReal.ofReal (CS * (1 + 2 * κ) * L) *
          eLpNorm (fun y => (max (v y) (-(δ / 2)) + δ) ^ (-(q / p))) (ENNReal.ofReal p)
            (volume.restrict B0) := by
        rw [e, ← hHv]
        ring

/-- The `L^P` norm of `V^{-t}`, `V = max v (-δ/2) + δ ≥ δ/2`, on a finite measure, through the
integral of `V^{-tP}`. -/
theorem Z4_eLpNorm_V {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {v : (Fin n → ℝ) → ℝ} (hv : AEMeasurable v μ) {δ t P : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hP : 0 < P) :
    eLpNorm (fun y => (max (v y) (-(δ / 2)) + δ) ^ (-t)) (ENNReal.ofReal P) μ =
      ENNReal.ofReal ((∫ y, (max (v y) (-(δ / 2)) + δ) ^ (-(t * P)) ∂μ) ^ (1 / P)) := by
  have hm : AEStronglyMeasurable (fun y => (max (v y) (-(δ / 2)) + δ) ^ (-t)) μ :=
    (((hv.max aemeasurable_const).add_const δ).pow_const _).aestronglyMeasurable
  have hL : MemLp (fun y => (max (v y) (-(δ / 2)) + δ) ^ (-t)) (ENNReal.ofReal P) μ :=
    MemLp.of_bound hm ((δ / 2) ^ (-t)) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (PLaplace.clipped_add_rpow_pos hδ (v y)).le]
      exact PLaplace.clipped_add_rpow_le (by linarith) hδ (v y))
  rw [PLaplace.eLpNorm_eq_integral hP hL fun y => (PLaplace.clipped_add_rpow_pos hδ (v y)).le]
  congr 3
  funext y
  rw [← Real.rpow_mul (PLaplace.clipped_add_pos hδ (v y)).le, neg_mul]

/-- The step `Z4_step` in real numbers: with `χ = n / (n - p)`,
`(∫_{B_{r₁}} V^{-qχ})^{1/(qχ)} ≤ (CS (1 + 2κ) 2M / (r₀ - r₁))^{p/q} (∫_{B_{r₀}} V^{-q})^{1/q}`. -/
theorem Z4_step_real {n : ℕ} {p κ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hκ0 : 0 < κ)
    {CS M : ℝ} (hCS : 0 < CS) (hM : 0 < M) {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hS : ∀ (w : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q p hp1.le w H →
      ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) →
        eLpNorm (fun x => η x * w x) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
            (volume.restrict (Q : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal CS * eLpNorm
            (fun x => len (η x • H x + w x • fun i => fderiv ℝ η x (Pi.single i 1)))
            (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))))
    (hcut : ∀ (x : Fin n → ℝ) (r R : ℝ), 0 ≤ r → r < R →
      ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {y | len (y - x) ≤ R} ∧ (∀ y, 0 ≤ η y) ∧ (∀ y, η y ≤ 1) ∧
        (∀ y, len (y - x) ≤ r → η y = 1) ∧
        ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ M / (R - r))
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hstruct : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ κ * ν * len ξ ^ (p - 1))
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hsup : IsSupersolution Q p b v G)
    (hv0 : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), 0 ≤ v y) {δ : ℝ} (hδ : 0 < δ)
    {q : ℝ} (hq : 0 < q) {x : Fin n → ℝ} {r1 r0 : ℝ} (hr1 : 0 < r1) (hr : r1 < r0)
    (hQ : {y : Fin n → ℝ | len (y - x) ≤ r0} ⊆ (Q : Set (Fin n → ℝ))) :
    (∫ y in (euclidBall x r1 : Set (Fin n → ℝ)),
        (max (v y) (-(δ / 2)) + δ) ^ (-(q * ((n : ℝ) / ((n : ℝ) - p))))) ^
        (1 / (q * ((n : ℝ) / ((n : ℝ) - p)))) ≤
      (CS * (1 + 2 * κ) * (2 * M / (r0 - r1))) ^ (p / q) *
        (∫ y in (euclidBall x r0 : Set (Fin n → ℝ)),
          (max (v y) (-(δ / 2)) + δ) ^ (-q)) ^ (1 / q) := by
  have hp0 : 0 < p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnp : 0 < (n : ℝ) - p := by linarith
  have hp0' : p ≠ 0 := hp0.ne'
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have hnp' : (n : ℝ) - p ≠ 0 := hnp.ne'
  have hq' : q ≠ 0 := hq.ne'
  have hqp : 0 ≤ q / p := (div_pos hq hp0).le
  have hPs : 0 < (n : ℝ) * p / ((n : ℝ) - p) := by positivity
  have h := Z4_step hp1 hκ0 hCS hM hS hcut hν hstruct hsup hv0 hδ hq hr1 hr hQ
  obtain ⟨hp1', hvG, -⟩ := id hsup
  have hCB : IsCompact {y : Fin n → ℝ | len (y - x) ≤ r0} := PLaplace.isCompact_euclidClosedBall
      x r0
  have hvCB : MemLp v (ENNReal.ofReal p)
      (volume.restrict {y : Fin n → ℝ | len (y - x) ≤ r0}) :=
    PLaplace.memLp_of_isCompact hvG.1 hCB hQ
  have hB0CB : (euclidBall x r0 : Set (Fin n → ℝ)) ⊆ {y | len (y - x) ≤ r0} := fun y hy =>
    le_of_lt (PLaplace.mem_euclidBall_iff.1 hy)
  have hB1CB : (euclidBall x r1 : Set (Fin n → ℝ)) ⊆ {y | len (y - x) ≤ r0} := fun y hy =>
    le_of_lt (lt_trans (PLaplace.mem_euclidBall_iff.1 hy) hr)
  have hv0m : AEMeasurable v (volume.restrict (euclidBall x r0 : Set (Fin n → ℝ))) :=
    (hvCB.mono_measure (Measure.restrict_mono hB0CB le_rfl)).aestronglyMeasurable.aemeasurable
  have hv1m : AEMeasurable v (volume.restrict (euclidBall x r1 : Set (Fin n → ℝ))) :=
    (hvCB.mono_measure (Measure.restrict_mono hB1CB le_rfl)).aestronglyMeasurable.aemeasurable
  have hfin0 : IsFiniteMeasure (volume.restrict (euclidBall x r0 : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset hB0CB hCB.measure_lt_top.ne)
  have hfin1 : IsFiniteMeasure (volume.restrict (euclidBall x r1 : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset hB1CB hCB.measure_lt_top.ne)
  rw [Z4_eLpNorm_V hv1m hδ hqp hPs, Z4_eLpNorm_V hv0m hδ hqp hp0] at h
  have e1 : q / p * ((n : ℝ) * p / ((n : ℝ) - p)) = q * ((n : ℝ) / ((n : ℝ) - p)) := by
    field_simp
  have e0 : q / p * p = q := div_mul_cancel₀ q hp0'
  rw [e1, e0] at h
  set I1 := ∫ y in (euclidBall x r1 : Set (Fin n → ℝ)),
    (max (v y) (-(δ / 2)) + δ) ^ (-(q * ((n : ℝ) / ((n : ℝ) - p)))) with hI1
  set I0 := ∫ y in (euclidBall x r0 : Set (Fin n → ℝ)),
    (max (v y) (-(δ / 2)) + δ) ^ (-q) with hI0
  have hI1p : 0 ≤ I1 := integral_nonneg fun y => (PLaplace.clipped_add_rpow_pos hδ (v y)).le
  have hI0p : 0 ≤ I0 := integral_nonneg fun y => (PLaplace.clipped_add_rpow_pos hδ (v y)).le
  set c := CS * (1 + 2 * κ) * (2 * M / (r0 - r1)) with hc
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hCS.le (by linarith))
    (div_nonneg (by linarith) (by linarith))
  rw [← ENNReal.ofReal_mul hc0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 (Real.rpow_nonneg hI0p _))] at h
  have hpq : 0 ≤ p / q := (div_pos hp0 hq).le
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hI1p _) h hpq
  rw [Real.mul_rpow hc0 (Real.rpow_nonneg hI0p _), ← Real.rpow_mul hI1p,
    ← Real.rpow_mul hI0p] at h2
  have e2 : 1 / ((n : ℝ) * p / ((n : ℝ) - p)) * (p / q) =
      1 / (q * ((n : ℝ) / ((n : ℝ) - p))) := by
    field_simp
  have e3 : 1 / p * (p / q) = 1 / q := by
    field_simp
  rw [e2, e3] at h2
  exact h2

/-- The rescaled step: dividing the integrals by `r^n` removes the radius from the step constant,
because `n / (s χ) + p / s = n / s` for `χ = n / (n - p)`. -/
theorem Z4_rescale {n p s r A B c : ℝ} (hn : 0 < n) (hnp : 0 < n - p) (hs : 0 < s)
    (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (h : A ^ (1 / (s * (n / (n - p)))) ≤ (c / r) ^ (p / s) * B ^ (1 / s)) :
    (A / r ^ n) ^ (1 / (s * (n / (n - p)))) ≤ c ^ (p / s) * (B / r ^ n) ^ (1 / s) := by
  have hrn : 0 < r ^ n := Real.rpow_pos_of_pos hr n
  have hn' : n ≠ 0 := hn.ne'
  have hnp' : n - p ≠ 0 := hnp.ne'
  have hs' : s ≠ 0 := hs.ne'
  have key : (r ^ n) ^ (1 / s) = (r ^ n) ^ (1 / (s * (n / (n - p)))) * r ^ (p / s) := by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    field_simp
    ring
  have h1 : 0 < (r ^ n) ^ (1 / (s * (n / (n - p)))) := Real.rpow_pos_of_pos hrn _
  have h2 : 0 < r ^ (p / s) := Real.rpow_pos_of_pos hr _
  have h1' := h1.ne'
  have h2' := h2.ne'
  rw [Real.div_rpow hA hrn.le, Real.div_rpow hB hrn.le, key]
  rw [Real.div_rpow hc hr.le] at h
  calc A ^ (1 / (s * (n / (n - p)))) / (r ^ n) ^ (1 / (s * (n / (n - p))))
      ≤ (c ^ (p / s) / r ^ (p / s) * B ^ (1 / s)) / (r ^ n) ^ (1 / (s * (n / (n - p)))) :=
        (div_le_div_iff_of_pos_right h1).2 h
    _ = c ^ (p / s) * (B ^ (1 / s) / ((r ^ n) ^ (1 / (s * (n / (n - p)))) * r ^ (p / s))) := by
        field_simp

/-- The iteration: if `Φ_{j+1} ≤ M₀^{c (j+1) θ^j} Φ_j` with `M₀ ≥ 1`, `c ≥ 0` and `0 ≤ θ < 1`,
then `Φ_j ≤ M₀^{c (θ/(1-θ)² + 1/(1-θ))} Φ_0` for every `j`, since
`∑ (i+1) θ^i = θ/(1-θ)² + 1/(1-θ)`. -/
theorem Z4_iterate {Φ : ℕ → ℝ} {M0 c θ : ℝ} (hM0 : 1 ≤ M0) (hc : 0 ≤ c) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hΦ : ∀ j, 0 ≤ Φ j)
    (hstep : ∀ j : ℕ, Φ (j + 1) ≤ M0 ^ (c * (((j : ℝ) + 1) * θ ^ j)) * Φ j) (j : ℕ) :
    Φ j ≤ M0 ^ (c * (θ / (1 - θ) ^ 2 + (1 - θ)⁻¹)) * Φ 0 := by
  have hM0p : 0 < M0 := by linarith
  have hind : ∀ j : ℕ,
      Φ j ≤ M0 ^ (c * ∑ i ∈ Finset.range j, ((i : ℝ) + 1) * θ ^ i) * Φ 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, Real.rpow_add hM0p]
      calc Φ (j + 1) ≤ M0 ^ (c * (((j : ℝ) + 1) * θ ^ j)) * Φ j := hstep j
        _ ≤ M0 ^ (c * (((j : ℝ) + 1) * θ ^ j)) *
            (M0 ^ (c * ∑ i ∈ Finset.range j, ((i : ℝ) + 1) * θ ^ i) * Φ 0) :=
          mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg hM0p.le _)
        _ = _ := by ring
  have hsum : HasSum (fun i : ℕ => ((i : ℝ) + 1) * θ ^ i) (θ / (1 - θ) ^ 2 + (1 - θ)⁻¹) := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := θ)
      (by rw [Real.norm_of_nonneg hθ0]; exact hθ1)
    have h2 := hasSum_geometric_of_lt_one hθ0 hθ1
    convert h1.add h2 using 1
    funext i
    ring
  have hle : ∑ i ∈ Finset.range j, ((i : ℝ) + 1) * θ ^ i ≤ θ / (1 - θ) ^ 2 + (1 - θ)⁻¹ :=
    sum_le_hasSum _ (fun i _ => mul_nonneg (by positivity) (pow_nonneg hθ0 i)) hsum
  refine (hind j).trans (mul_le_mul_of_nonneg_right ?_ (hΦ 0))
  exact Real.rpow_le_rpow_of_exponent_le hM0 (mul_le_mul_of_nonneg_left hle hc)

end Z4Helpers

/-- Moser iteration for negative powers: for every `p₀ > 0` there is `C ≥ 1` such that for every
structural field on `Q`, ball `B(x, 2r) ≤ Q`, nonnegative weak supersolution `v` in `B(x, 2r)` and
`δ > 0`, the essential infimum of `v + δ` on `B(x, r)` is a real `m ≥ δ` and
`(⨍_{B(x, 3r/2)} (v + δ)^(-p₀))^(-1/p₀) ≤ C m`. -/
theorem rpow_neg_mean_le_essInf (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ)
    {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → euclidBall x (2 * r) ≤ Q →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        IsSupersolution (euclidBall x (2 * r)) p b v G →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ v y) →
        ∀ δ : ℝ, 0 < δ → ∃ m : ℝ, δ ≤ m ∧
          essInf (fun y => ((v y + δ : ℝ) : EReal))
              (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = (m : EReal) ∧
          (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀)) ^ (-1 / p₀) ≤
            C * m := by
  obtain ⟨hp2, hpn⟩ := hp
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnp : 0 < (n : ℝ) - p := by linarith
  have hn2 : 2 ≤ n := by
    have h : (2 : ℝ) < n := by linarith
    exact_mod_cast h.le
  have hκ0 : 0 < κ := by linarith
  have hp₀' : p₀ ≠ 0 := hp₀.ne'
  obtain ⟨CS, hCS, hS⟩ := PLaplace.sobolev_mul hn2 hp1.le hpn
  obtain ⟨M, hM, hcut⟩ := PLaplace.exists_cutoff n
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = (n : ℝ) / ((n : ℝ) - p) := ⟨_, rfl⟩
  have hχ1 : 1 < χ := by
    rw [hχ, one_lt_div hnp]
    linarith
  have hχ0 : 0 < χ := by linarith
  have hχ0' : χ ≠ 0 := hχ0.ne'
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = χ⁻¹ := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    exact (inv_pos.2 hχ0).le
  have hθ1 : θ < 1 := by
    rw [hθ]
    exact inv_lt_one_of_one_lt₀ hχ1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = CS * (1 + 2 * κ) * (2 * M) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg hCS.le (by linarith)) (by linarith)
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, M0 = max (4 * K) 2 := ⟨_, rfl⟩
  have hM02 : 2 ≤ M0 := by
    rw [hM0]
    exact le_max_right _ _
  have hM0K : 4 * K ≤ M0 := by
    rw [hM0]
    exact le_max_left _ _
  have hM01 : 1 ≤ M0 := by linarith
  obtain ⟨Kinf, hKinf⟩ : ∃ Kinf : ℝ,
      Kinf = M0 ^ (p / p₀ * (θ / (1 - θ) ^ 2 + (1 - θ)⁻¹)) := ⟨_, rfl⟩
  have hKinf0 : 0 < Kinf := by
    rw [hKinf]
    exact Real.rpow_pos_of_pos (by linarith) _
  refine ⟨max 1 (Kinf * 3 ^ ((n : ℝ) / p₀)), le_max_left _ _, ?_⟩
  intro Q b ν hν hSt x r hr hBQ v G hsup hv0 δ hδ
  have hBQ' : (euclidBall x (2 * r) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) :=
    fun y hy => hBQ hy
  have hstruct : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))),
      ∀ ξ : Fin n → ℝ, ν * len ξ ^ p ≤ dot (b y ξ) ξ ∧ len (b y ξ) ≤ κ * ν * len ξ ^ (p - 1) :=
    ae_restrict_of_ae_restrict_of_subset hBQ' hSt.2.2
  obtain ⟨hp1', hvG, -⟩ := id hsup
  have hrn : 0 < r ^ (n : ℝ) := Real.rpow_pos_of_pos hr _
  have hrn' : r ^ (n : ℝ) ≠ 0 := hrn.ne'
  -- radii, exponents and the normalized moments
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun j => r + r / 2 ^ (j + 1) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun j => p₀ * χ ^ j := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ → ℝ → ℝ, I = fun σ ρ' =>
      ∫ y in (euclidBall x ρ' : Set (Fin n → ℝ)), (max (v y) (-(δ / 2)) + δ) ^ (-σ) :=
    ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ, Φ = fun j => (I (s j) (ρ j) / r ^ (n : ℝ)) ^ (1 / s j) :=
    ⟨_, rfl⟩
  have hIpos : ∀ σ ρ', 0 ≤ I σ ρ' := fun σ ρ' => by
    simp only [hI]
    exact integral_nonneg fun y => (PLaplace.clipped_add_rpow_pos hδ (v y)).le
  have hρgt : ∀ j, r < ρ j := fun j => by
    simp only [hρ]
    have : 0 < r / 2 ^ (j + 1) := by positivity
    linarith
  have hρle : ∀ j, ρ j ≤ 3 / 2 * r := fun j => by
    simp only [hρ]
    have h2 : (2 : ℝ) ≤ 2 ^ (j + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : r / 2 ^ (j + 1) ≤ r / 2 := div_le_div_of_nonneg_left hr.le two_pos h2
    linarith
  have hρ0 : ρ 0 = 3 / 2 * r := by
    simp only [hρ]
    ring
  have hρdiff : ∀ j, ρ j - ρ (j + 1) = r / 2 ^ (j + 2) := fun j => by
    simp only [hρ]
    field_simp
    ring
  have hs_pos : ∀ j, 0 < s j := fun j => by
    simp only [hs]
    positivity
  have hs0 : s 0 = p₀ := by simp only [hs, pow_zero, mul_one]
  have hs_succ : ∀ j, s (j + 1) = s j * χ := fun j => by
    simp only [hs]
    ring
  have hs_inv : ∀ j, p / s j = p / p₀ * θ ^ j := fun j => by
    simp only [hs]
    rw [hθ, inv_pow]
    field_simp
  -- the closed balls inside `B(x, 2r)`
  have hQj : ∀ j, {y : Fin n → ℝ | len (y - x) ≤ ρ j} ⊆
      (euclidBall x (2 * r) : Set (Fin n → ℝ)) := fun j y hy =>
    PLaplace.mem_euclidBall_iff.2 (lt_of_le_of_lt (le_trans hy (hρle j)) (by linarith))
  -- one step of the iteration, rescaled
  have hstep : ∀ j, Φ (j + 1) ≤ (4 * K * 2 ^ j) ^ (p / s j) * Φ j := by
    intro j
    have hr1 : 0 < ρ (j + 1) := lt_trans hr (hρgt (j + 1))
    have hrr : ρ (j + 1) < ρ j := by
      have h1 := hρdiff j
      have h2 : 0 < r / 2 ^ (j + 2) := by positivity
      linarith
    have h := Z4_step_real hp1 hpn hκ0 hCS hM (hS _) hcut hν hstruct hsup hv0 hδ (hs_pos j)
      hr1 hrr (hQj j)
    have e : ∀ σ ρ', (∫ y in (euclidBall x ρ' : Set (Fin n → ℝ)),
        (max (v y) (-(δ / 2)) + δ) ^ (-σ)) = I σ ρ' := fun σ ρ' => by rw [hI]
    have hcj : CS * (1 + 2 * κ) * (2 * M / (ρ j - ρ (j + 1))) = 4 * K * 2 ^ j / r := by
      rw [hρdiff j, hK]
      field_simp
      ring
    rw [e, e, hcj] at h
    have h' := Z4_rescale hn0 hnp (hs_pos j) hr (hIpos _ _) (hIpos _ _) (by positivity) h
    rw [← hχ, ← hs_succ] at h'
    simp only [hΦ]
    exact h'
  -- the factor of the step
  have hfac : ∀ j : ℕ, (4 * K * 2 ^ j) ^ (p / s j) ≤
      M0 ^ (p / p₀ * (((j : ℝ) + 1) * θ ^ j)) := by
    intro j
    have h1 : 4 * K * 2 ^ j ≤ M0 ^ (j + 1) := by
      rw [pow_succ']
      exact mul_le_mul hM0K (pow_le_pow_left₀ (by norm_num) hM02 j) (by positivity)
        (by linarith)
    have hpos : 0 ≤ p / s j := (div_pos hp0 (hs_pos j)).le
    calc (4 * K * 2 ^ j) ^ (p / s j) ≤ (M0 ^ (j + 1)) ^ (p / s j) :=
          Real.rpow_le_rpow (by positivity) h1 hpos
      _ = M0 ^ (((j : ℝ) + 1) * (p / s j)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
      _ = M0 ^ (p / p₀ * (((j : ℝ) + 1) * θ ^ j)) := by
          rw [hs_inv j]
          congr 1
          ring
  have hΦnn : ∀ j, 0 ≤ Φ j := fun j => by
    simp only [hΦ]
    exact Real.rpow_nonneg (div_nonneg (hIpos _ _) hrn.le) _
  have hiter : ∀ j, Φ j ≤ Kinf * Φ 0 := by
    intro j
    rw [hKinf]
    refine Z4_iterate hM01 (div_pos hp0 hp₀).le hθ0 hθ1 hΦnn (fun j => ?_) j
    exact (hstep j).trans (mul_le_mul_of_nonneg_right (hfac j) (hΦnn j))
  -- the lower bound on `B(x, r)`
  have hBr : (euclidBall x r : Set (Fin n → ℝ)) ⊆ euclidBall x (2 * r) := fun y hy =>
    PLaplace.mem_euclidBall_iff.2 (lt_trans (PLaplace.mem_euclidBall_iff.1 hy) (by linarith))
  have hv0r : ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), 0 ≤ v y :=
    ae_restrict_of_ae_restrict_of_subset hBr hv0
  have hlow : ∀ t : ℝ, 0 < t → t * (Kinf * Φ 0) < 1 →
      ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), t < v y + δ := by
    intro t ht htc
    have hc00 : 0 ≤ t * (Kinf * Φ 0) := mul_nonneg ht.le (mul_nonneg hKinf0.le (hΦnn 0))
    have hmeas : ∀ j, volume.restrict (euclidBall x r : Set (Fin n → ℝ))
        {y | max (v y) (-(δ / 2)) + δ ≤ t} ≤
        ENNReal.ofReal (r ^ (n : ℝ) * (t * (Kinf * Φ 0)) ^ s j) := by
      intro j
      have hρr : (euclidBall x r : Set (Fin n → ℝ)) ⊆ euclidBall x (ρ j) := fun y hy =>
        PLaplace.mem_euclidBall_iff.2 (lt_trans (PLaplace.mem_euclidBall_iff.1 hy) (hρgt j))
      have hCB : IsCompact {y : Fin n → ℝ | len (y - x) ≤ ρ j} :=
          PLaplace.isCompact_euclidClosedBall x (ρ j)
      have hBCB : (euclidBall x (ρ j) : Set (Fin n → ℝ)) ⊆ {y | len (y - x) ≤ ρ j} :=
        fun y hy => le_of_lt (PLaplace.mem_euclidBall_iff.1 hy)
      have hfin : IsFiniteMeasure (volume.restrict (euclidBall x (ρ j) : Set (Fin n → ℝ))) :=
        isFiniteMeasure_restrict.2 (measure_ne_top_of_subset hBCB hCB.measure_lt_top.ne)
      have hvm : AEMeasurable v (volume.restrict (euclidBall x (ρ j) : Set (Fin n → ℝ))) :=
        ((PLaplace.memLp_of_isCompact hvG.1 hCB (hQj j)).mono_measure
          (Measure.restrict_mono hBCB le_rfl)).aestronglyMeasurable.aemeasurable
      have hgm : AEMeasurable (fun y => (max (v y) (-(δ / 2)) + δ) ^ (-s j))
          (volume.restrict (euclidBall x (ρ j) : Set (Fin n → ℝ))) :=
        ((hvm.max aemeasurable_const).add_const δ).pow_const _
      have hint : Integrable (fun y => (max (v y) (-(δ / 2)) + δ) ^ (-s j))
          (volume.restrict (euclidBall x (ρ j) : Set (Fin n → ℝ))) :=
        memLp_one_iff_integrable.1 (MemLp.of_bound hgm.aestronglyMeasurable
          ((δ / 2) ^ (-s j)) (ae_of_all _ fun y => by
            rw [Real.norm_of_nonneg (PLaplace.clipped_add_rpow_pos hδ (v y)).le]
            exact PLaplace.clipped_add_rpow_le (by linarith [hs_pos j]) hδ (v y)))
      have hIeq : ENNReal.ofReal (I (s j) (ρ j)) =
          ∫⁻ y, ENNReal.ofReal ((max (v y) (-(δ / 2)) + δ) ^ (-s j))
            ∂(volume.restrict (euclidBall x (ρ j) : Set (Fin n → ℝ))) := by
        simp only [hI]
        exact ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun y => (PLaplace.clipped_add_rpow_pos hδ (v y)).le)
      have hmk := mul_meas_ge_le_lintegral₀
        (μ := volume.restrict (euclidBall x (ρ j) : Set (Fin n → ℝ))) hgm.ennreal_ofReal
        (ENNReal.ofReal (t ^ (-s j)))
      have hsub : {y | max (v y) (-(δ / 2)) + δ ≤ t} ⊆
          {y | ENNReal.ofReal (t ^ (-s j)) ≤
            ENNReal.ofReal ((max (v y) (-(δ / 2)) + δ) ^ (-s j))} := fun y hy =>
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (PLaplace.clipped_add_pos hδ (v y)) hy
          (by linarith [hs_pos j]))
      have hA : ENNReal.ofReal (t ^ (-s j)) * volume.restrict (euclidBall x r : Set (Fin n → ℝ))
          {y | max (v y) (-(δ / 2)) + δ ≤ t} ≤ ENNReal.ofReal (I (s j) (ρ j)) := by
        rw [hIeq]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le) hmk
        exact (Measure.le_iff'.1 (Measure.restrict_mono hρr le_rfl) _).trans (measure_mono hsub)
      have hIΦ : I (s j) (ρ j) = r ^ (n : ℝ) * Φ j ^ s j := by
        simp only [hΦ]
        rw [← Real.rpow_mul (div_nonneg (hIpos _ _) hrn.le), one_div_mul_cancel (hs_pos j).ne',
          Real.rpow_one]
        field_simp
      have hIle : I (s j) (ρ j) ≤ r ^ (n : ℝ) * (Kinf * Φ 0) ^ s j := by
        rw [hIΦ]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hΦnn j) (hiter j) (hs_pos j).le)
          hrn.le
      have htpos : 0 < t ^ s j := Real.rpow_pos_of_pos ht _
      calc volume.restrict (euclidBall x r : Set (Fin n → ℝ)) {y | max (v y) (-(δ / 2)) + δ ≤ t}
          = ENNReal.ofReal (t ^ s j) * (ENNReal.ofReal (t ^ (-s j)) *
              volume.restrict (euclidBall x r : Set (Fin n → ℝ))
                {y | max (v y) (-(δ / 2)) + δ ≤ t}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul htpos.le, ← Real.rpow_add ht, add_neg_cancel,
              Real.rpow_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (t ^ s j) * ENNReal.ofReal (I (s j) (ρ j)) :=
            mul_le_mul_of_nonneg_left hA zero_le
        _ ≤ ENNReal.ofReal (t ^ s j) * ENNReal.ofReal (r ^ (n : ℝ) * (Kinf * Φ 0) ^ s j) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hIle) zero_le
        _ = ENNReal.ofReal (r ^ (n : ℝ) * (t * (Kinf * Φ 0)) ^ s j) := by
            rw [← ENNReal.ofReal_mul htpos.le,
              Real.mul_rpow ht.le (mul_nonneg hKinf0.le (hΦnn 0))]
            congr 1
            ring
    have hlim : Filter.Tendsto (fun j => ENNReal.ofReal (r ^ (n : ℝ) * (t * (Kinf * Φ 0)) ^ s j))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto s Filter.atTop Filter.atTop := by
        rw [hs]
        exact (tendsto_pow_atTop_atTop_of_one_lt hχ1).const_mul_atTop hp₀
      have h2 := (tendsto_rpow_atTop_of_base_lt_one (t * (Kinf * Φ 0)) (by linarith) htc).comp h1
      have h3 := h2.const_mul (r ^ (n : ℝ))
      rw [mul_zero] at h3
      simpa using ENNReal.tendsto_ofReal h3
    have hS0 : volume.restrict (euclidBall x r : Set (Fin n → ℝ))
        {y | max (v y) (-(δ / 2)) + δ ≤ t} = 0 :=
      le_antisymm (ge_of_tendsto' hlim hmeas) zero_le
    have hae : ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))),
        t < max (v y) (-(δ / 2)) + δ := by
      rw [ae_iff]
      simpa only [not_lt] using hS0
    filter_upwards [hae, hv0r] with y hy hvy
    rwa [max_eq_left (by linarith : -(δ / 2) ≤ v y)] at hy
  -- the essential infimum
  have hxr : x ∈ (euclidBall x r : Set (Fin n → ℝ)) := by
    rw [PLaplace.mem_euclidBall_iff, sub_self, PLaplace.len_zero]
    exact hr
  have hBrpos : 0 < volume (euclidBall x r : Set (Fin n → ℝ)) :=
    (euclidBall x r).isOpen.measure_pos volume ⟨x, hxr⟩
  set E := essInf (fun y => ((v y + δ : ℝ) : EReal))
    (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) with hE
  have hEδ : ((δ : ℝ) : EReal) ≤ E := by
    refine le_essInf_of_ae_le _ ?_
    filter_upwards [hv0r] with y hy
    exact EReal.coe_le_coe_iff.2 (by linarith)
  have hEtop : E ≠ ⊤ := by
    intro hEt
    have h1 := ae_essInf_le (μ := volume.restrict (euclidBall x r : Set (Fin n → ℝ)))
      (f := fun y => ((v y + δ : ℝ) : EReal))
    rw [← hE, hEt] at h1
    have h2 : ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), False :=
      h1.mono fun y hy => by simp at hy
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h2
    exact hBrpos.ne' h2
  have hEbot : E ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot δ) hEδ
  have hEm : E = ((E.toReal : ℝ) : EReal) := (EReal.coe_toReal hEtop hEbot).symm
  have hmδ : δ ≤ E.toReal := by
    have h := hEδ
    rw [hEm] at h
    exact EReal.coe_le_coe_iff.1 h
  refine ⟨E.toReal, hmδ, hEm, ?_⟩
  have hlowm : ∀ t : ℝ, 0 < t → t * (Kinf * Φ 0) < 1 → t ≤ E.toReal := by
    intro t ht htc
    have h1 : ((t : ℝ) : EReal) ≤ E := by
      refine le_essInf_of_ae_le _ ?_
      filter_upwards [hlow t ht htc] with y hy
      exact EReal.coe_le_coe_iff.2 hy.le
    rw [hEm] at h1
    exact EReal.coe_le_coe_iff.1 h1
  -- the mean on `B(x, 3r/2)`
  have hB32 : (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) ⊆ euclidBall x (2 * r) :=
    fun y hy => PLaplace.mem_euclidBall_iff.2 (lt_trans (PLaplace.mem_euclidBall_iff.1 hy) (by
        linarith))
  have hv032 : ∀ᵐ y ∂(volume.restrict (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ))),
      0 ≤ v y :=
    ae_restrict_of_ae_restrict_of_subset hB32 hv0
  have hI0 : I p₀ (3 / 2 * r) =
      ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀) := by
    simp only [hI]
    refine integral_congr_ae ?_
    filter_upwards [hv032] with y hy
    rw [max_eq_left (by linarith)]
  have hxB32 : x ∈ (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) := by
    rw [PLaplace.mem_euclidBall_iff, sub_self, PLaplace.len_zero]
    linarith
  have hB32ball : (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) ⊆ Metric.ball x (3 / 2 * r) :=
    fun y hy => Metric.mem_ball.2 (lt_of_le_of_lt
      ((dist_eq_norm y x).symm ▸ PLaplace.norm_le_len (y - x)) (PLaplace.mem_euclidBall_iff.1 hy))
  have hVle' : volume (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) ≤
      ENNReal.ofReal ((3 * r) ^ n) := by
    refine (measure_mono hB32ball).trans (le_of_eq ?_)
    rw [Real.volume_pi_ball x (by positivity), Fintype.card_fin]
    congr 2
    ring
  have hVpos' : 0 < volume (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) :=
    (euclidBall x (3 / 2 * r)).isOpen.measure_pos volume ⟨x, hxB32⟩
  have hVpos : 0 < volume.real (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) :=
    ENNReal.toReal_pos hVpos'.ne' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVle')
  have hVle : volume.real (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) ≤ (3 * r) ^ n :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hVle'
  have hint0 : 0 ≤ ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀) := by
    rw [← hI0]
    exact hIpos _ _
  set Av := ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀) with hAv
  have hAvI : ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀) =
      volume.real (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) * Av := by
    rw [hAv, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul]
  have hAv0 : 0 ≤ Av := by
    rw [hAv, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hVpos.le) hint0
  have hm0 : 0 < E.toReal := lt_of_lt_of_le hδ hmδ
  rcases hAv0.eq_or_lt with hA0 | hApos
  · rw [← hA0, Real.zero_rpow (div_ne_zero (by norm_num) hp₀')]
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hm0.le
  have hΦ0 : Φ 0 ≤ 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀) := by
    simp only [hΦ]
    rw [hs0, hρ0, hI0, hAvI]
    calc (volume.real (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) * Av / r ^ (n : ℝ)) ^
          (1 / p₀)
        ≤ ((3 * r) ^ n * Av / r ^ (n : ℝ)) ^ (1 / p₀) :=
          Real.rpow_le_rpow (div_nonneg (mul_nonneg hVpos.le hApos.le) hrn.le)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hVle hApos.le) hrn.le)
            (by positivity)
      _ = (3 ^ (n : ℝ) * Av) ^ (1 / p₀) := by
          congr 1
          rw [mul_pow, ← Real.rpow_natCast r n, ← Real.rpow_natCast 3 n]
          field_simp
      _ = 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀) := by
          rw [Real.mul_rpow (by positivity) hApos.le, ← Real.rpow_mul (by norm_num), mul_one_div]
  have hD : 0 < Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀) := by positivity
  have hm1 : 1 ≤ Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀) * E.toReal := by
    by_contra hcon
    rw [not_le] at hcon
    have hmD : E.toReal < 1 / (Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀)) := by
      rw [lt_div_iff₀ hD]
      linarith
    have ht1 : E.toReal < (E.toReal + 1 / (Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀))) / 2 := by
      linarith
    have ht2 : (E.toReal + 1 / (Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀))) / 2 <
        1 / (Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀)) := by
      linarith
    have ht0 : 0 < (E.toReal + 1 / (Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀))) / 2 := by
      linarith
    have htc : (E.toReal + 1 / (Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀))) / 2 *
        (Kinf * Φ 0) < 1 := by
      calc (E.toReal + 1 / (Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀))) / 2 * (Kinf * Φ 0)
          ≤ (E.toReal + 1 / (Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀))) / 2 *
              (Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀)) := by
            refine mul_le_mul_of_nonneg_left ?_ ht0.le
            calc Kinf * Φ 0 ≤ Kinf * (3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀)) :=
                  mul_le_mul_of_nonneg_left hΦ0 hKinf0.le
              _ = Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀) := by ring
        _ < 1 / (Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀)) *
              (Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀)) :=
            mul_lt_mul_of_pos_right ht2 hD
        _ = 1 := by field_simp
    exact absurd (hlowm _ ht0 htc) (not_le.2 ht1)
  have hAp : 0 < Av ^ (1 / p₀) := Real.rpow_pos_of_pos hApos _
  rw [show (-1 / p₀) = -(1 / p₀) by ring, Real.rpow_neg hApos.le]
  calc (Av ^ (1 / p₀))⁻¹ = (Av ^ (1 / p₀))⁻¹ * 1 := (mul_one _).symm
    _ ≤ (Av ^ (1 / p₀))⁻¹ * (Kinf * 3 ^ ((n : ℝ) / p₀) * Av ^ (1 / p₀) * E.toReal) :=
        mul_le_mul_of_nonneg_left hm1 (inv_nonneg.2 hAp.le)
    _ = Kinf * 3 ^ ((n : ℝ) / p₀) * E.toReal := by
        field_simp
    _ ≤ max 1 (Kinf * 3 ^ ((n : ℝ) / p₀)) * E.toReal :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hm0.le

end PLaplace.Positive

end
