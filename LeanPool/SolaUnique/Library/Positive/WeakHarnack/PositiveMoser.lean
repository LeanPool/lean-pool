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
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import LeanPool.SolaUnique.Library.Common.Mollification
public import LeanPool.SolaUnique.Library.Common.Potential.LevelEnergy
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls

/-!
# Moser iteration for positive powers

`rpow_mean_le_rpow_mean`: for `2 < p < n`, `κ ≥ 1`, `0 < p₀ ≤ 1` and
`0 < q < n(p-1)/(n-p)` there is `C ≥ 1` such that for every structural field on `Q ⊇ B(x, 2r)`,
nonnegative weak supersolution `v` in `B(x, 2r)` and `δ > 0`, `U = v + δ` has `U^q` integrable
on `B(x, r)` and `(⨍_{B(x,r)} U^q)^(1/q) ≤ C (⨍_{B(x,3r/2)} U^p₀)^(1/p₀)`. Euclidean balls are
`euclidBall`; `χ = n/(n-p)`.

1. Caccioppoli (`Z5_core`): test with `φ = η^p F(v)`, `F t = (max t (-δ/2) + δ)^(-a)`,
   `0 < a < p - 1`, a bounded Lipschitz function of `v` (`lipschitz_comp_locJet`), times `η^p`
   (`bounded_mul_locJet`); the sign is extended from smooth nonnegative tests by mollification
   (`PLaplace.integral_dot_signedPower_nonneg`). Coercivity, growth and the Young bound give
   `∫ η^p U^(-a-1) |G|^p ≤ (2 p κ s^(1-p) / a) ∫ U^(p-1-a) |∇η|^p` with `p κ s = a/2`.
2. One step (`Z5_step`), `d = p - 1 - a ∈ (0, p - 1)`, radii `ρ' < ρ`, `ρ - ρ' ≥ l r`: with the
   cutoff `PLaplace.exists_cutoff` and `w = U^(d/p)` (again `lipschitz_comp_locJet`), the pointwise
   bound `|D(η w)|^p ≤ 2^p ((d/p)^p η^p U^(-a-1) |G|^p + U^d |∇η|^p)`, Caccioppoli and the
   Sobolev inequality for `η w ∈ W^{1,p}_0` (`Z5_sobolev_mul`: `sobolev_zero` after
   `mem_zeroTraceSubspace_of_isCompact`) give `U^(dχ)` integrable on `B(x, ρ')` (the `MemLp`
   clause of `sobolev_zero`) and, after the scaling bookkeeping `Z5_scale`,
   `(r^{-n} ∫_{B(x,ρ')} U^(dχ))^(1/(dχ)) ≤ K (r^{-n} ∫_{B(x,ρ)} U^d)^(1/d)`.
3. Iteration (`Z5_iter`): take `j` with `q/p₀ < χ^j` and start from `s₀ = q/χ^j ≤ p₀`;
   `s_k = s₀ χ^k`, `ρ_k = 3r/2 - k r/(2(j+1))`, so `s_j = q`, `ρ_j ≥ r`, and every input
   exponent `s_k ≤ q/χ < p - 1`, `k < j`.
4. Assembly: `|B(x, r)| ≥ (2r/n)^n`, `|B(x, 3r/2)| ≤ (3r)^n` (supremum-norm balls), and Jensen
   (`Z5_jensen`, `ConvexOn.map_set_average_le`) from `s₀` to `p₀` on `B(x, 3r/2)`.
The radii `3r/2 → r` of the statement are used as given; the last step ends on `B(x, ρ_j)`,
`ρ_j ≥ r`, and the mean over `B(x, r)` is bounded through `B(x, r) ⊆ B(x, ρ_j)`.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Positive

section Z5Helpers

open Filter Topology Metric
open scoped Convolution ENNReal NNReal

/-! ### Euclidean length and dot product -/

theorem Z5_norm_len {n : ℕ} (z : Fin n → ℝ) : ‖len z‖ = len z :=
  Real.norm_of_nonneg (PLaplace.len_nonneg z)

/-- `(x + y)^p ≤ 2^p (x^p + y^p)` for `x, y ≥ 0`, `p ≥ 0`. -/
theorem Z5_add_rpow_le {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have hm : x + y ≤ 2 * max x y := by
    have := le_max_left x y
    have := le_max_right x y
    linarith
  calc (x + y) ^ p ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (by positivity) hm hp
    _ = 2 ^ p * max x y ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left hx)
    _ ≤ 2 ^ p * (x ^ p + y ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total x y with h | h
        · rw [max_eq_right h]
          linarith [Real.rpow_nonneg hx p]
        · rw [max_eq_left h]
          linarith [Real.rpow_nonneg hy p]

/-! ### Local jets, patches and integrability -/

/-! ### Cutoffs and the Sobolev inequality for a cut-off jet -/

/-- If `(w, H)` is a local `W^{1,p}` jet in `Q` and `η` is a smooth cutoff with compact support
in `Q`, then `η w ∈ W^{1,p}_0(Q)` with gradient `η H + w Dη`; `sobolev_zero` puts `η w` in
`L^{p*}(Q)` and bounds `‖η w‖_{p*}` by `C ‖ |η H + w Dη| ‖_p`. -/
theorem Z5_sobolev_mul {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ)
      (H : (Fin n → ℝ) → (Fin n → ℝ)), MemSobolevLoc Q p hp1 w H →
      ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) →
        MemLp (fun x => η x * w x) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
            (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        MemLp (fun x => len (η x • H x + w x • fun i => fderiv ℝ η x (Pi.single i 1)))
            (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        eLpNorm (fun x => η x * w x) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
            (volume.restrict (Q : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal C * eLpNorm
            (fun x => len (η x • H x + w x • fun i => fderiv ℝ η x (Pi.single i 1)))
            (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨C, hC, hS⟩ := sobolev_zero hn p hpn
  refine ⟨C, hC, fun Q w H hwH η hη hηc hηQ => ?_⟩
  obtain ⟨hwL, hHL, hW⟩ := hwH
  have hK : IsCompact (tsupport η) := hηc.isCompact
  have hKm : MeasurableSet (tsupport η) := hK.measurableSet
  set Dη : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ η x (Pi.single i 1) with hDη
  set F : (Fin n → ℝ) → (Fin n → ℝ) := fun x => η x • H x + w x • Dη x with hF
  have hDηc : Continuous Dη :=
    continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDηK : ∀ x, x ∉ tsupport η → Dη x = 0 := fun x hx => by
    have : x ∉ tsupport (fderiv ℝ η) := fun h => hx (tsupport_fderiv_subset ℝ h)
    funext i
    simp [hDη, image_eq_zero_of_notMem_tsupport this]
  obtain ⟨Mη, hMη⟩ := hη.continuous.bounded_above_of_compact_support hηc
  obtain ⟨MD, hMD⟩ := hDηc.bounded_above_of_compact_support (HasCompactSupport.intro hK hDηK)
  have hwK : MemLp w (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    PLaplace.memLp_of_isCompact hwL hK hηQ
  have hHK : MemLp H (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    PLaplace.memLp_of_isCompact hHL hK hηQ
  have hf : MemLp (fun x => η x * w x) (ENNReal.ofReal p)
      (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine PLaplace.memLp_of_vanish _ hKm ?_ fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    refine (hwK.norm.const_mul Mη).mono'
      (hη.continuous.aestronglyMeasurable.mul hwK.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMη x) (norm_nonneg _)
  have hFm : MemLp F (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine PLaplace.memLp_of_vanish _ hKm ?_ fun x hx => by
      simp only [hF]
      rw [image_eq_zero_of_notMem_tsupport hx, hDηK x hx]
      simp
    refine ((hHK.norm.const_mul Mη).add (hwK.norm.const_mul MD)).mono'
      ((hη.continuous.aestronglyMeasurable.smul hHK.aestronglyMeasurable).add
        (hwK.aestronglyMeasurable.smul hDηc.aestronglyMeasurable))
      (Eventually.of_forall fun x => ?_)
    calc ‖F x‖ ≤ ‖η x • H x‖ + ‖w x • Dη x‖ := norm_add_le _ _
      _ = ‖η x‖ * ‖H x‖ + ‖w x‖ * ‖Dη x‖ := by rw [norm_smul, norm_smul]
      _ ≤ Mη * ‖H x‖ + ‖w x‖ * MD := by
          gcongr
          · exact hMη x
          · exact hMD x
      _ = Mη * ‖H x‖ + MD * ‖w x‖ := by ring
  set e := EuclideanSpace.equiv (Fin n) ℝ with he
  have hFE : MemLp (fun x => e.symm (F x)) (ENNReal.ofReal p)
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    e.symm.toContinuousLinearMap.comp_memLp' hFm
  have hjet := PLaplace.hasWeakGradient_smooth_mul hW
    (fun L hL hLQ => PLaplace.integrableOn_of_isCompact hwL hL hLQ) hη
  have hmem : HasWeakGradient Q (⇑(hf.toLp _)) (fun x i => (hFE.toLp _) x i) := by
    refine PLaplace.hasWeakGradient_congr_ae hjet hf.coeFn_toLp.symm ?_
    filter_upwards [hFE.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  let z : SobolevSpace Q p := ⟨WithLp.toLp _ (hf.toLp _, hFE.toLp _), hmem⟩
  have hzv : z.value = hf.toLp _ := rfl
  have hzg : z.grad = hFE.toLp _ := rfl
  have hz0 : z ∈ zeroTraceSubspace Q p := by
    refine mem_zeroTraceSubspace_of_isCompact z hK hηQ ?_
    filter_upwards [hf.coeFn_toLp] with x hx hxK
    rw [hzv, hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  obtain ⟨hmS, hb⟩ := hS Q ⟨z, hz0⟩
  change MemLp (⇑z.value) _ _ at hmS
  change eLpNorm (⇑z.value) _ _ ≤ _ * eLpNorm (⇑z.grad) _ _ at hb
  have hzae : (⇑z.value) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] fun x => η x * w x := by
    rw [hzv]
    exact hf.coeFn_toLp
  have e1 : eLpNorm (⇑z.value) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
      (volume.restrict (Q : Set (Fin n → ℝ))) =
      eLpNorm (fun x => η x * w x) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict (Q : Set (Fin n → ℝ))) :=
    eLpNorm_congr_ae hzae
  have e2 : eLpNorm (⇑z.grad) (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) =
      eLpNorm (fun x => len (F x)) (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (PLaplace.continuous_len.comp_aestronglyMeasurable hFm.aestronglyMeasurable) ?_
    rw [hzg]
    filter_upwards [hFE.coeFn_toLp] with x hx
    rw [hx, Real.norm_of_nonneg (PLaplace.len_nonneg _)]
    exact PLaplace.norm_symm_eq_len _
  rw [e1, e2] at hb
  exact ⟨hmS.ae_eq hzae, PLaplace.memLp_len hFm, hb⟩

/-! ### The Caccioppoli inequality for the test `η^p (v + δ)^(-a)` -/

/-- Caccioppoli inequality for the negative power `-a`, `0 < a < p - 1`, of `U = v + δ`: with
`p κ s = a/2`, `∫_Q η^p U^(-a-1) |G|^p ≤ (2 p κ s^(1-p) / a) ∫_Q U^(p-1-a) |∇η|^p`, and the
left integrand is integrable. Test with `φ = η^p F(v)`, `F t = (max t (-δ/2) + δ)^(-a)`, extend
the sign by `PLaplace.integral_dot_signedPower_nonneg`, and absorb with `PLaplace.young_mul_rpow`.
-/
theorem Z5_core {n : ℕ} {p κ a s : ℝ} (hp1 : 1 < p) (hκ0 : 0 < κ) (ha0 : 0 < a)
    (hap : a < p - 1) (hs0 : 0 < s) (hps : p * κ * s = a / 2)
    {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hstruct : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ κ * ν * len ξ ^ (p - 1))
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hsup : IsSupersolution Q p b v G)
    (hv0 : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), 0 ≤ v y) {δ : ℝ} (hδ : 0 < δ)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ))) (hη0 : ∀ x, 0 ≤ η x) :
    Integrable (fun x => η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p))
        (volume.restrict (Q : Set (Fin n → ℝ))) ∧
      (∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) ≤
        2 * p * κ * s ^ (1 - p) / a *
          ∫ x in (Q : Set (Fin n → ℝ)),
            (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
  have hp0 : p ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
  have hpm : 0 < p - 1 := sub_pos.2 hp1
  have hd0 : 0 < p - 1 - a := by linarith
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
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => (max t (-(δ / 2)) + δ) ^ (-a) := ⟨_, rfl⟩
  have hFpos : ∀ t, 0 < F t := fun t => by rw [hF]; exact PLaplace.clipped_add_rpow_pos hδ t
  have hFle : ∀ t, F t ≤ (δ / 2) ^ (-a) := fun t => by
    rw [hF]
    exact PLaplace.clipped_add_rpow_le (by linarith) hδ t
  have hFv : ∀ t, 0 ≤ t → F t = (t + δ) ^ (-a) := fun t ht => by
    subst hF
    simp only [max_eq_left (show -(δ / 2) ≤ t by linarith)]
  have hFd : ∀ t, 0 ≤ t → deriv F t = -a * (t + δ) ^ (-a - 1) := fun t ht => by
    rw [hF]
    exact PLaplace.deriv_clipped_add_rpow hδ ht
  obtain ⟨KF, hKF⟩ : ∃ K : NNReal, LipschitzWith K F := by
    rw [hF]
    exact PLaplace.exists_lipschitzWith_clipped_add_rpow (by linarith) hδ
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
    memLp_top_of_bound (hw.1 V' hV' hV'Q).aestronglyMeasurable ((δ / 2) ^ (-a))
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
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) := PLaplace.memLp_len hGV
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
    refine hDη_int.bdd_mul (c := C1 * (δ / 2) ^ (-a))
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
      0 ≤ η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p) ∧
        a * ν * (η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) ≤ J1 x := by
    filter_upwards [hv0T, hstT] with x hvx hx
    have hU : 0 < v x + δ := by linarith
    have hl0 := PLaplace.len_nonneg (G x)
    refine ⟨mul_nonneg (Real.rpow_nonneg (hη0 x) p)
      (mul_nonneg (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg hl0 p)), ?_⟩
    rw [hJ1x x, hFd _ hvx]
    have hA : 0 ≤ a * η x ^ p * (v x + δ) ^ (-a - 1) :=
      mul_nonneg (mul_nonneg ha0.le (Real.rpow_nonneg (hη0 x) p)) (Real.rpow_nonneg hU.le _)
    calc a * ν * (η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p))
        = (a * η x ^ p * (v x + δ) ^ (-a - 1)) * (ν * len (G x) ^ p) := by ring
      _ ≤ (a * η x ^ p * (v x + δ) ^ (-a - 1)) * dot (b x (G x)) (G x) :=
          mul_le_mul_of_nonneg_left (hx (G x)).1 hA
      _ = η x ^ p * -(-a * (v x + δ) ^ (-a - 1)) * dot (b x (G x)) (G x) := by ring
  have hup : ∀ᵐ x ∂(volume.restrict (thickening (d₀ / 2) (tsupport η))),
      J2 x ≤ κ * ν * s * (η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) +
        κ * ν * s ^ (1 - p) * ((v x + δ) ^ (p - 1 - a) *
          len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) := by
    filter_upwards [hv0T, hstT] with x hvx hx
    have hU : 0 < v x + δ := by linarith
    have hl0 := PLaplace.len_nonneg (G x)
    have hD0 := PLaplace.len_nonneg (fun i => fderiv ℝ η x (Pi.single i 1))
    have hm0 : 0 ≤ η x ^ (p - 1) * (v x + δ) ^ (-a) :=
      mul_nonneg (Real.rpow_nonneg (hη0 x) _) (Real.rpow_nonneg hU.le _)
    have hu1 : 0 ≤ (v x + δ) ^ (-(a + 1) / p) := Real.rpow_nonneg hU.le _
    have hu2 : 0 ≤ (v x + δ) ^ ((p - 1 - a) / p) := Real.rpow_nonneg hU.le _
    have hA0 : 0 ≤ η x * ((v x + δ) ^ (-(a + 1) / p) * len (G x)) :=
      mul_nonneg (hη0 x) (mul_nonneg hu1 hl0)
    have hB0 : 0 ≤ (v x + δ) ^ ((p - 1 - a) / p) *
        len (fun i => fderiv ℝ η x (Pi.single i 1)) := mul_nonneg hu2 hD0
    have hκν : 0 ≤ κ * ν := mul_nonneg hκ0.le hν.le
    have eAB : η x ^ (p - 1) * (v x + δ) ^ (-a) *
        (len (G x) ^ (p - 1) * len (fun i => fderiv ℝ η x (Pi.single i 1))) =
        (η x * ((v x + δ) ^ (-(a + 1) / p) * len (G x))) ^ (p - 1) *
          ((v x + δ) ^ ((p - 1 - a) / p) * len (fun i => fderiv ℝ η x (Pi.single i 1))) := by
      rw [Real.mul_rpow (hη0 x) (mul_nonneg hu1 hl0), Real.mul_rpow hu1 hl0,
        ← Real.rpow_mul hU.le]
      have e : (v x + δ) ^ (-a) =
          (v x + δ) ^ (-(a + 1) / p * (p - 1)) * (v x + δ) ^ ((p - 1 - a) / p) := by
        rw [← Real.rpow_add hU]
        congr 1
        field_simp
        ring
      rw [e]
      ring
    have eA : (η x * ((v x + δ) ^ (-(a + 1) / p) * len (G x))) ^ p =
        η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p) := by
      rw [Real.mul_rpow (hη0 x) (mul_nonneg hu1 hl0), Real.mul_rpow hu1 hl0,
        ← Real.rpow_mul hU.le, div_mul_cancel₀ _ hp0, neg_add']
    have eB : ((v x + δ) ^ ((p - 1 - a) / p) *
        len (fun i => fderiv ℝ η x (Pi.single i 1))) ^ p =
        (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
      rw [Real.mul_rpow hu2 hD0, ← Real.rpow_mul hU.le, div_mul_cancel₀ _ hp0]
    rw [hJ2x x, hFv _ hvx]
    calc η x ^ (p - 1) * (v x + δ) ^ (-a) *
          dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1))
        ≤ η x ^ (p - 1) * (v x + δ) ^ (-a) *
          (len (b x (G x)) * len (fun i => fderiv ℝ η x (Pi.single i 1))) :=
          mul_le_mul_of_nonneg_left (PLaplace.dot_le _ _) hm0
      _ ≤ η x ^ (p - 1) * (v x + δ) ^ (-a) *
          (κ * ν * len (G x) ^ (p - 1) * len (fun i => fderiv ℝ η x (Pi.single i 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hx (G x)).2 hD0) hm0
      _ = κ * ν * ((η x * ((v x + δ) ^ (-(a + 1) / p) * len (G x))) ^ (p - 1) *
          ((v x + δ) ^ ((p - 1 - a) / p) * len (fun i => fderiv ℝ η x (Pi.single i 1)))) := by
          rw [← eAB]
          ring
      _ ≤ κ * ν * (s * (η x * ((v x + δ) ^ (-(a + 1) / p) * len (G x))) ^ p +
          s ^ (1 - p) * ((v x + δ) ^ ((p - 1 - a) / p) *
            len (fun i => fderiv ℝ η x (Pi.single i 1))) ^ p) :=
          mul_le_mul_of_nonneg_left (PLaplace.young_mul_rpow hp1 hs0 hA0 hB0) hκν
      _ = _ := by
          rw [eA, eB]
          ring
  -- integrability of the two sides
  have hvm : AEMeasurable v (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    (hvG.1 W hVc hVQ).aestronglyMeasurable.aemeasurable
  have he_meas : AEStronglyMeasurable
      (fun x => η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    ((hη.continuous.measurable.pow_const p).aemeasurable.mul
      (((hvm.add_const δ).pow_const (-a - 1)).mul
        (hlenV.aestronglyMeasurable.aemeasurable.pow_const p))).aestronglyMeasurable
  have he_int : Integrable (fun x => η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    refine (hJ1int.div_const (a * ν)).mono' he_meas ?_
    filter_upwards [hlow] with x hx
    rw [Real.norm_of_nonneg hx.1, le_div_iff₀ (mul_pos ha0 hν)]
    linarith [hx.2]
  have hTfin : volume (thickening (d₀ / 2) (tsupport η)) ≠ ⊤ :=
    ((measure_mono (μ := volume) (subset_closure (s := thickening (d₀ / 2) (tsupport η)))).trans_lt
      hVc.measure_lt_top).ne
  have hUd : IntegrableOn (fun x => (v x + δ) ^ (p - 1 - a)) (thickening (d₀ / 2) (tsupport η)) :=
    PLaplace.integrableOn_rpow hTfin (by linarith) hd0.le (by linarith) hδ (hvG.1 W hVc hVQ) hv0T
  have hB_cont : Continuous fun x => len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p :=
    (PLaplace.continuous_len.comp (continuous_pi fun i =>
      (hη.continuous_fderiv (by simp)).clm_apply continuous_const)).rpow_const
      fun _ => Or.inr (by linarith)
  have hB_supp : HasCompactSupport fun x => len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    refine (hηc.fderiv ℝ).mono fun x hx h0 => hx ?_
    simp [h0, len, dot, Real.zero_rpow hp0]
  obtain ⟨CB, hCB⟩ := hB_cont.bounded_above_of_compact_support hB_supp
  have hB_int : Integrable (fun x => (v x + δ) ^ (p - 1 - a) *
      len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    Integrable.mul_bdd (c := CB) hUd hB_cont.aestronglyMeasurable (ae_of_all _ fun x => hCB x)
  -- the integral inequalities
  have h1 : a * ν * ∫ x in thickening (d₀ / 2) (tsupport η),
      η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p) ≤
      ∫ x in thickening (d₀ / 2) (tsupport η), J1 x := by
    rw [← integral_const_mul]
    exact integral_mono_ae (he_int.const_mul _) hJ1int (hlow.mono fun x hx => hx.2)
  have h2 : (∫ x in thickening (d₀ / 2) (tsupport η), J1 x) ≤
      p * ∫ x in thickening (d₀ / 2) (tsupport η), J2 x := by
    linarith [hSμ, hSeq]
  have h3 : (∫ x in thickening (d₀ / 2) (tsupport η), J2 x) ≤
      κ * ν * s * (∫ x in thickening (d₀ / 2) (tsupport η),
        η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) +
      κ * ν * s ^ (1 - p) * ∫ x in thickening (d₀ / 2) (tsupport η),
        (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (he_int.const_mul _) (hB_int.const_mul _)]
    exact integral_mono_ae hJ2int ((he_int.const_mul _).add (hB_int.const_mul _)) hup
  -- back to `Q`
  have hXQ : (∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) =
      ∫ x in thickening (d₀ / 2) (tsupport η),
        η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hdQ
      fun x hx => ?_
    change η x ^ p * _ = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKT h), Real.zero_rpow hp0, zero_mul]
  have hYQ : (∫ x in (Q : Set (Fin n → ℝ)), (v x + δ) ^ (p - 1 - a) *
        len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) =
      ∫ x in thickening (d₀ / 2) (tsupport η), (v x + δ) ^ (p - 1 - a) *
        len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hdQ
      fun x hx => ?_
    have h0 : fderiv ℝ η x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKT (tsupport_fderiv_subset ℝ h))
    change (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p = 0
    simp [h0, len, dot, Real.zero_rpow hp0]
  have hXint : Integrable (fun x => η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p))
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    IntegrableOn.of_forall_sdiff_eq_zero he_int Q.isOpen.measurableSet fun x hx => by
      change η x ^ p * _ = 0
      rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKT h), Real.zero_rpow hp0, zero_mul]
  refine ⟨hXint, ?_⟩
  rw [hXQ, hYQ]
  -- absorb
  have h4 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith)))
  have h5 : p * (κ * ν * s * (∫ x in thickening (d₀ / 2) (tsupport η),
        η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) +
      κ * ν * s ^ (1 - p) * ∫ x in thickening (d₀ / 2) (tsupport η),
        (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) =
      (p * κ * s) * ν * (∫ x in thickening (d₀ / 2) (tsupport η),
        η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) +
      p * κ * ν * s ^ (1 - p) * ∫ x in thickening (d₀ / 2) (tsupport η),
        (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by ring
  rw [h5, hps] at h4
  have h6 : ν * (a * ∫ x in thickening (d₀ / 2) (tsupport η),
        η x ^ p * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) ≤
      ν * (2 * p * κ * s ^ (1 - p) * ∫ x in thickening (d₀ / 2) (tsupport η),
        (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) := by
    linarith
  have h7 := le_of_mul_le_mul_left h6 hν
  rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
  linarith

/-! ### One step of the iteration -/

/-- Scaling bookkeeping for one step: from `I'^(1/p*) ≤ CS (c (M/h)^p I)^(1/p)` with `h ≥ l r`,
`p* = np/(n-p)`, to the normalized bound
`(r^{-n} I')^(1/(dχ)) ≤ CS^(p/d) (c M^p)^(1/d) l^(-p/d) (r^{-n} I)^(1/d)`, `χ = n/(n-p)`. -/
theorem Z5_scale {n : ℕ} {p d CS c M I I' r h l : ℝ} (hp : 0 < p) (hpn : p < (n : ℝ))
    (hd : 0 < d) (hCS : 0 ≤ CS) (hc : 0 ≤ c) (hM : 0 ≤ M) (hI : 0 ≤ I) (hI' : 0 ≤ I')
    (hr : 0 < r) (hl : 0 < l) (hh : l * r ≤ h)
    (H : I' ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) ≤ CS * (c * (M / h) ^ p * I) ^ (1 / p)) :
    ((r ^ n)⁻¹ * I') ^ (1 / (d * ((n : ℝ) / ((n : ℝ) - p)))) ≤
      CS ^ (p / d) * (c * M ^ p) ^ (1 / d) * l ^ (-(p / d)) * ((r ^ n)⁻¹ * I) ^ (1 / d) := by
  have hN : (0 : ℝ) < n := by linarith
  have hnp : 0 < (n : ℝ) - p := by linarith
  have hp' : p ≠ 0 := hp.ne'
  have hd' : d ≠ 0 := hd.ne'
  have hnp' : (n : ℝ) - p ≠ 0 := hnp.ne'
  have hN' : (n : ℝ) ≠ 0 := hN.ne'
  have hrN : (r ^ n : ℝ) = r ^ (n : ℝ) := (Real.rpow_natCast r n).symm
  have hrpos : 0 < r ^ (n : ℝ) := Real.rpow_pos_of_pos hr _
  have hlr : 0 < l * r := mul_pos hl hr
  obtain ⟨J', hJ'⟩ : ∃ J' : ℝ, J' = (r ^ n)⁻¹ * I' := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = (r ^ n)⁻¹ * I := ⟨_, rfl⟩
  rw [← hJ', ← hJ]
  have hJ'0 : 0 ≤ J' := by rw [hJ']; positivity
  have hJ0 : 0 ≤ J := by rw [hJ]; positivity
  have eI' : I' = r ^ (n : ℝ) * J' := by
    rw [hJ', hrN, ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]
  have eI : I = r ^ (n : ℝ) * J := by
    rw [hJ, hrN, ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]
  have hMh : (M / h) ^ p ≤ (M / (l * r)) ^ p :=
    Real.rpow_le_rpow (div_nonneg hM (hlr.le.trans hh)) (div_le_div_of_nonneg_left hM hlr hh)
      hp.le
  have H1 : I' ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) ≤
      CS * (c * (M / (l * r)) ^ p * I) ^ (1 / p) := by
    refine H.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (mul_nonneg hc
      (Real.rpow_nonneg (div_nonneg hM (hlr.le.trans hh)) _)) hI) ?_ (by positivity)) hCS)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMh hc) hI
  have eL : I' ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) =
      r ^ (((n : ℝ) - p) / p) * J' ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) := by
    rw [eI', Real.mul_rpow hrpos.le hJ'0, ← Real.rpow_mul hr.le]
    congr 2
    field_simp
  have e1 : c * (M / (l * r)) ^ p * I = (c * M ^ p * l ^ (-p)) * (r ^ ((n : ℝ) - p) * J) := by
    rw [eI, Real.div_rpow hM hlr.le, Real.mul_rpow hl.le hr.le, Real.rpow_sub hr,
      Real.rpow_neg hl.le]
    have : 0 < l ^ p := Real.rpow_pos_of_pos hl p
    have : 0 < r ^ p := Real.rpow_pos_of_pos hr p
    field_simp
  have hcm' : 0 ≤ c * M ^ p * l ^ (-p) := by positivity
  have eR : (c * (M / (l * r)) ^ p * I) ^ (1 / p) =
      r ^ (((n : ℝ) - p) / p) * ((c * M ^ p * l ^ (-p)) ^ (1 / p) * J ^ (1 / p)) := by
    rw [e1, Real.mul_rpow hcm' (by positivity), Real.mul_rpow (by positivity) hJ0,
      ← Real.rpow_mul hr.le, show ((n : ℝ) - p) * (1 / p) = ((n : ℝ) - p) / p by ring]
    ring
  have hr0 : 0 < r ^ (((n : ℝ) - p) / p) := Real.rpow_pos_of_pos hr _
  have H2 : J' ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) ≤
      CS * ((c * M ^ p * l ^ (-p)) ^ (1 / p) * J ^ (1 / p)) := by
    have H1' : r ^ (((n : ℝ) - p) / p) * J' ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) ≤
        r ^ (((n : ℝ) - p) / p) * (CS * ((c * M ^ p * l ^ (-p)) ^ (1 / p) * J ^ (1 / p))) := by
      rw [← eL]
      calc _ ≤ _ := H1
        _ = _ := by rw [eR]; ring
    exact le_of_mul_le_mul_left H1' hr0
  have eE : 1 / (d * ((n : ℝ) / ((n : ℝ) - p))) =
      1 / ((n : ℝ) * p / ((n : ℝ) - p)) * (p / d) := by
    field_simp
  have hcm : 0 ≤ c * M ^ p := by positivity
  have hA1 : 0 ≤ (c * M ^ p * l ^ (-p)) ^ (1 / p) := by positivity
  have hA2 : 0 ≤ J ^ (1 / p) := by positivity
  have f1 : ((c * M ^ p * l ^ (-p)) ^ (1 / p)) ^ (p / d) =
      (c * M ^ p) ^ (1 / d) * l ^ (-(p / d)) := by
    rw [← Real.rpow_mul hcm', Real.mul_rpow hcm (by positivity), ← Real.rpow_mul hl.le,
      show 1 / p * (p / d) = 1 / d by field_simp, show -p * (1 / d) = -(p / d) by ring]
  have f2 : (J ^ (1 / p)) ^ (p / d) = J ^ (1 / d) := by
    rw [← Real.rpow_mul hJ0, show 1 / p * (p / d) = 1 / d by field_simp]
  rw [eE, Real.rpow_mul hJ'0]
  calc (J' ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p)))) ^ (p / d)
      ≤ (CS * ((c * M ^ p * l ^ (-p)) ^ (1 / p) * J ^ (1 / p))) ^ (p / d) :=
        Real.rpow_le_rpow (by positivity) H2 (by positivity)
    _ = CS ^ (p / d) * (c * M ^ p) ^ (1 / d) * l ^ (-(p / d)) * J ^ (1 / d) := by
        rw [Real.mul_rpow hCS (mul_nonneg hA1 hA2), Real.mul_rpow hA1 hA2, f1, f2]
        ring

/-- One step of the Moser iteration for a positive power `0 < d < p - 1`: between radii
`ρ' < ρ` with `ρ - ρ' ≥ l r` and `B̄(x, ρ) ⊆ Ω`, `U^(dχ)` is integrable on `B(x, ρ')` and
`(r^{-n} ∫_{B(x,ρ')} U^(dχ))^(1/(dχ)) ≤ K (r^{-n} ∫_{B(x,ρ)} U^d)^(1/d)`, `χ = n/(n-p)`.
Caccioppoli (`Z5_core` with `a = p - 1 - d`) bounds the gradient of `η U^(d/p)`, and the
Sobolev inequality (`Z5_sobolev_mul`) raises the moment. -/
theorem Z5_step {n : ℕ} (hn : 2 ≤ n) {p κ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hκ0 : 0 < κ) {d : ℝ} (hd0 : 0 < d) (hdp : d < p - 1) {l : ℝ} (hl : 0 < l) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      (∀ᵐ y ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
        ν * len ξ ^ p ≤ dot (b y ξ) ξ ∧ len (b y ξ) ≤ κ * ν * len ξ ^ (p - 1)) →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), IsSupersolution Ω p b v G →
      (∀ᵐ y ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ v y) → ∀ δ : ℝ, 0 < δ →
      ∀ (x : Fin n → ℝ) (r ρ' ρ : ℝ), 0 < r → 0 < ρ' → l * r ≤ ρ - ρ' →
        {y | len (y - x) ≤ ρ} ⊆ (Ω : Set (Fin n → ℝ)) →
        IntegrableOn (fun y => (v y + δ) ^ (d * ((n : ℝ) / ((n : ℝ) - p))))
            (euclidBall x ρ' : Set (Fin n → ℝ)) ∧
          ((r ^ n)⁻¹ * ∫ y in (euclidBall x ρ' : Set (Fin n → ℝ)),
              (v y + δ) ^ (d * ((n : ℝ) / ((n : ℝ) - p)))) ^
              (1 / (d * ((n : ℝ) / ((n : ℝ) - p)))) ≤
            K * ((r ^ n)⁻¹ * ∫ y in (euclidBall x ρ : Set (Fin n → ℝ)), (v y + δ) ^ d) ^
              (1 / d) := by
  have hp0 : 0 < p := by linarith
  have hp0' : p ≠ 0 := hp0.ne'
  have hd0' : d ≠ 0 := hd0.ne'
  have hn0 : (0 : ℝ) < n := by linarith
  have hnp : 0 < (n : ℝ) - p := by linarith
  have hnp' : (n : ℝ) - p ≠ 0 := hnp.ne'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = p - 1 - d := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  have hap : a < p - 1 := by rw [ha]; linarith
  have hpa : p - 1 - a = d := by rw [ha]; ring
  have hpκ : 0 < 2 * p * κ := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = a / (2 * p * κ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hps : p * κ * s = a / 2 := by
    rw [hs, mul_div_assoc', div_eq_div_iff hpκ.ne' two_ne_zero]
    ring
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * p * κ * s ^ (1 - p) / a := ⟨_, rfl⟩
  obtain ⟨CS, hCS, hSob⟩ := Z5_sobolev_mul hn hp1.le hpn
  obtain ⟨M, hM, hcut⟩ := PLaplace.exists_cutoff n
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 2 ^ p * ((d / p) ^ p * A + 1) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hc00 : 0 < c0 := by rw [hc0]; positivity
  refine ⟨CS ^ (p / d) * (c0 * (2 * M) ^ p) ^ (1 / d) * l ^ (-(p / d)), by positivity, ?_⟩
  intro Ω b ν hν hstr v G hsup hv0 δ hδ x r ρ' ρ hr hρ' hlr hρΩ
  have hρρ : 0 < ρ - ρ' := lt_of_lt_of_le (mul_pos hl hr) hlr
  have hρ : 0 < ρ := by linarith
  have hΩm : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  have hBρ'm : MeasurableSet (euclidBall x ρ' : Set (Fin n → ℝ)) :=
    (euclidBall x ρ').isOpen.measurableSet
  have hBρΩ : (euclidBall x ρ : Set (Fin n → ℝ)) ⊆ Ω := fun y hy =>
    hρΩ (le_of_lt (PLaplace.mem_euclidBall_iff.1 hy))
  have hBρ'Bρ : (euclidBall x ρ' : Set (Fin n → ℝ)) ⊆ euclidBall x ρ := fun y hy =>
    PLaplace.mem_euclidBall_iff.2 (lt_trans (PLaplace.mem_euclidBall_iff.1 hy) (by linarith))
  have hBsub : (euclidBall x ρ' : Set (Fin n → ℝ)) ⊆ Ω := hBρ'Bρ.trans hBρΩ
  -- the cutoff between `B(x, ρ')` and `B(x, (ρ + ρ')/2)`
  obtain ⟨η, hη, hηc, hηs, hη0, -, hηone, hDη⟩ :=
    hcut x ρ' ((ρ + ρ') / 2) hρ'.le (by linarith)
  have hRL : M / ((ρ + ρ') / 2 - ρ') = 2 * M / (ρ - ρ') := by
    rw [show (ρ + ρ') / 2 - ρ' = (ρ - ρ') / 2 by ring]
    field_simp
  rw [hRL] at hDη
  have hηB : tsupport η ⊆ (euclidBall x ρ : Set (Fin n → ℝ)) := hηs.trans fun y hy =>
    PLaplace.mem_euclidBall_iff.2 (lt_of_le_of_lt hy (by linarith))
  have hηΩ : tsupport η ⊆ (Ω : Set (Fin n → ℝ)) := hηB.trans hBρΩ
  -- the Caccioppoli inequality
  obtain ⟨hXint, hXle⟩ := Z5_core hp1 hκ0 ha0 hap hs0 hps hν hstr hsup hv0 hδ hη hηc hηΩ hη0
  rw [hpa, ← hA] at hXle
  -- the jet `w = U^(d/p)`
  obtain ⟨hp1', hvG, -⟩ := hsup
  obtain ⟨Fw, hFw⟩ : ∃ F : ℝ → ℝ, F = fun t => (max t (-(δ / 2)) + δ) ^ (d / p) := ⟨_, rfl⟩
  have hdp1 : d / p ≤ 1 := by rw [div_le_one hp0]; linarith
  obtain ⟨Kw, hKw⟩ : ∃ K : NNReal, LipschitzWith K Fw := by
    rw [hFw]
    exact PLaplace.exists_lipschitzWith_clipped_add_rpow hdp1 hδ
  have hFwv : ∀ t, 0 ≤ t → Fw t = (t + δ) ^ (d / p) := fun t ht => by
    subst hFw
    simp only [max_eq_left (show -(δ / 2) ≤ t by linarith)]
  have hFwd : ∀ t, 0 ≤ t → deriv Fw t = d / p * (t + δ) ^ (d / p - 1) := fun t ht => by
    rw [hFw]
    exact PLaplace.deriv_clipped_add_rpow hδ ht
  have hFwpos : ∀ t, 0 < Fw t := fun t => by rw [hFw]; exact PLaplace.clipped_add_rpow_pos hδ t
  have hjet := lipschitz_comp_locJet hp1' hvG hKw
  obtain ⟨hmS, hmF, hSb⟩ := hSob Ω (Fw ∘ v) (fun y => deriv Fw (v y) • G y) hjet η hη hηc hηΩ
  -- the gradient of `η w` against the Caccioppoli quantities
  have hpt : ∀ᵐ y ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      len (η y • (deriv Fw (v y) • G y) + (Fw ∘ v) y •
          fun i => fderiv ℝ η y (Pi.single i 1)) ^ p ≤
        2 ^ p * ((d / p) ^ p * (η y ^ p * ((v y + δ) ^ (-a - 1) * len (G y) ^ p)) +
          (v y + δ) ^ d * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) := by
    filter_upwards [hv0] with y hy
    have hU : 0 < v y + δ := by linarith
    have hl0 := PLaplace.len_nonneg (G y)
    have hD0 := PLaplace.len_nonneg (fun i => fderiv ℝ η y (Pi.single i 1))
    have hdp0 : 0 ≤ d / p := div_nonneg hd0.le hp0.le
    have hu1 : 0 ≤ (v y + δ) ^ (d / p - 1) := Real.rpow_nonneg hU.le _
    have hu2 : 0 ≤ (v y + δ) ^ (d / p) := Real.rpow_nonneg hU.le _
    have e1 : len (η y • (deriv Fw (v y) • G y)) =
        η y * (d / p * (v y + δ) ^ (d / p - 1) * len (G y)) := by
      rw [PLaplace.len_smul, PLaplace.len_smul, hFwd _ hy, abs_of_nonneg (hη0 y),
        abs_of_nonneg (mul_nonneg hdp0 hu1)]
    have e2 : len ((Fw ∘ v) y • fun i => fderiv ℝ η y (Pi.single i 1)) =
        (v y + δ) ^ (d / p) * len (fun i => fderiv ℝ η y (Pi.single i 1)) := by
      rw [PLaplace.len_smul, Function.comp_apply, hFwv _ hy, abs_of_nonneg hu2]
    have e3 : (η y * (d / p * (v y + δ) ^ (d / p - 1) * len (G y))) ^ p =
        (d / p) ^ p * (η y ^ p * ((v y + δ) ^ (-a - 1) * len (G y) ^ p)) := by
      rw [Real.mul_rpow (hη0 y) (mul_nonneg (mul_nonneg hdp0 hu1) hl0),
        Real.mul_rpow (mul_nonneg hdp0 hu1) hl0, Real.mul_rpow hdp0 hu1, ← Real.rpow_mul hU.le]
      have e : (d / p - 1) * p = -a - 1 := by
        rw [ha, sub_mul, div_mul_cancel₀ _ hp0']
        ring
      rw [e]
      ring
    have e4 : ((v y + δ) ^ (d / p) * len (fun i => fderiv ℝ η y (Pi.single i 1))) ^ p =
        (v y + δ) ^ d * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p := by
      rw [Real.mul_rpow hu2 hD0, ← Real.rpow_mul hU.le, div_mul_cancel₀ _ hp0']
    calc len (η y • (deriv Fw (v y) • G y) + (Fw ∘ v) y •
          fun i => fderiv ℝ η y (Pi.single i 1)) ^ p
        ≤ (len (η y • (deriv Fw (v y) • G y)) +
            len ((Fw ∘ v) y • fun i => fderiv ℝ η y (Pi.single i 1))) ^ p :=
          Real.rpow_le_rpow (PLaplace.len_nonneg _) (PLaplace.len_add_le _ _) hp0.le
      _ ≤ 2 ^ p * (len (η y • (deriv Fw (v y) • G y)) ^ p +
            len ((Fw ∘ v) y • fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) :=
          Z5_add_rpow_le hp0.le (PLaplace.len_nonneg _) (PLaplace.len_nonneg _)
      _ = _ := by rw [e1, e2, e3, e4]
  -- integrability
  have hLFint : Integrable (fun y => len (η y • (deriv Fw (v y) • G y) + (Fw ∘ v) y •
      fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := hmF.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    simpa only [Z5_norm_len] using h
  have hcpt : IsCompact {y : Fin n → ℝ | len (y - x) ≤ ρ} := PLaplace.isCompact_euclidClosedBall x ρ
  have hvK : MemLp v (ENNReal.ofReal p) (volume.restrict {y : Fin n → ℝ | len (y - x) ≤ ρ}) :=
    PLaplace.memLp_of_isCompact hvG.1 hcpt hρΩ
  have hvBρ : MemLp v (ENNReal.ofReal p) (volume.restrict (euclidBall x ρ : Set (Fin n → ℝ))) :=
    hvK.mono_measure (Measure.restrict_mono (fun y hy => le_of_lt (PLaplace.mem_euclidBall_iff.1
        hy))
      le_rfl)
  have hv0Bρ : ∀ᵐ y ∂(volume.restrict (euclidBall x ρ : Set (Fin n → ℝ))), 0 ≤ v y :=
    ae_restrict_of_ae_restrict_of_subset hBρΩ hv0
  have hUd : IntegrableOn (fun y => (v y + δ) ^ d) (euclidBall x ρ : Set (Fin n → ℝ)) :=
    PLaplace.integrableOn_rpow (PLaplace.volume_euclidBall_lt_top x hρ).ne hp0 hd0.le (by
        linarith) hδ
      hvBρ hv0Bρ
  have hDb : ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p ≤ (2 * M / (ρ - ρ')) ^ p :=
    fun y => Real.rpow_le_rpow (PLaplace.len_nonneg _) (hDη y) hp0.le
  have hDcont : Continuous fun y => len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p :=
    (PLaplace.continuous_len.comp (continuous_pi fun i =>
      (hη.continuous_fderiv (by simp)).clm_apply continuous_const)).rpow_const
      fun _ => Or.inr hp0.le
  have hDK : ∀ y, y ∉ tsupport η → len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p = 0 := by
    intro y hy
    have h0 : fderiv ℝ η y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hy (tsupport_fderiv_subset ℝ h)
    simp [h0, len, dot, Real.zero_rpow hp0']
  have hYBρ : IntegrableOn (fun y => (v y + δ) ^ d *
      len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) (euclidBall x ρ : Set (Fin n → ℝ)) :=
    Integrable.mul_bdd (c := (2 * M / (ρ - ρ')) ^ p) hUd hDcont.aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (PLaplace.len_nonneg _) _)]
        exact hDb y)
  have hYΩ : Integrable (fun y => (v y + δ) ^ d *
      len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hYBρ.of_forall_sdiff_eq_zero hΩm fun y hy => by
      change (v y + δ) ^ d * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p = 0
      rw [hDK y fun h => hy.2 (hηB h), mul_zero]
  -- the gradient bound in integrals
  have hI1 : (∫ y in (Ω : Set (Fin n → ℝ)), len (η y • (deriv Fw (v y) • G y) + (Fw ∘ v) y •
      fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) ≤
      c0 * ∫ y in (Ω : Set (Fin n → ℝ)), (v y + δ) ^ d *
        len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p := by
    calc _ ≤ ∫ y in (Ω : Set (Fin n → ℝ)),
          2 ^ p * ((d / p) ^ p * (η y ^ p * ((v y + δ) ^ (-a - 1) * len (G y) ^ p)) +
            (v y + δ) ^ d * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) :=
          integral_mono_ae hLFint (((hXint.const_mul _).add hYΩ).const_mul _) hpt
      _ = 2 ^ p * ((d / p) ^ p * (∫ y in (Ω : Set (Fin n → ℝ)),
            η y ^ p * ((v y + δ) ^ (-a - 1) * len (G y) ^ p)) +
          ∫ y in (Ω : Set (Fin n → ℝ)), (v y + δ) ^ d *
            len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) := by
          rw [integral_const_mul, integral_add (hXint.const_mul _) hYΩ, integral_const_mul]
      _ ≤ 2 ^ p * ((d / p) ^ p * (A * ∫ y in (Ω : Set (Fin n → ℝ)), (v y + δ) ^ d *
            len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) +
          ∫ y in (Ω : Set (Fin n → ℝ)), (v y + δ) ^ d *
            len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) := by
          gcongr
      _ = _ := by rw [hc0]; ring
  have hI2 : (∫ y in (Ω : Set (Fin n → ℝ)), (v y + δ) ^ d *
        len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) ≤
      (2 * M / (ρ - ρ')) ^ p * ∫ y in (euclidBall x ρ : Set (Fin n → ℝ)), (v y + δ) ^ d := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩm hBρΩ fun y hy => by
        change (v y + δ) ^ d * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p = 0
        rw [hDK y fun h => hy.2 (hηB h), mul_zero],
      ← integral_const_mul]
    refine integral_mono_ae hYBρ (Integrable.const_mul hUd _) ?_
    filter_upwards [hv0Bρ] with y hy
    rw [mul_comm ((2 * M / (ρ - ρ')) ^ p)]
    exact mul_le_mul_of_nonneg_left (hDb y) (Real.rpow_nonneg (by linarith) _)
  -- the Sobolev side on the inner ball
  have hps0 : 0 < (n : ℝ) * p / ((n : ℝ) - p) := by positivity
  have hηB' : ∀ y ∈ (euclidBall x ρ' : Set (Fin n → ℝ)), η y = 1 := fun y hy =>
    hηone y (le_of_lt (PLaplace.mem_euclidBall_iff.1 hy))
  have hae' : (fun y => η y * (Fw ∘ v) y)
      =ᵐ[volume.restrict (euclidBall x ρ' : Set (Fin n → ℝ))] (Fw ∘ v) :=
    ae_restrict_of_forall_mem hBρ'm fun y hy => by
      change η y * (Fw ∘ v) y = (Fw ∘ v) y
      rw [hηB' y hy, one_mul]
  have hmS' : MemLp (Fw ∘ v) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
      (volume.restrict (euclidBall x ρ' : Set (Fin n → ℝ))) :=
    (hmS.mono_measure (Measure.restrict_mono hBsub le_rfl)).ae_eq hae'
  have hE1 : eLpNorm (Fw ∘ v) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
      (volume.restrict (euclidBall x ρ' : Set (Fin n → ℝ))) ≤
      eLpNorm (fun y => η y * (Fw ∘ v) y) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (eLpNorm_congr_ae hae').symm.le.trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono hBsub le_rfl))
  have hE2 := PLaplace.eLpNorm_eq_integral hps0 hmS' fun y => (hFwpos (v y)).le
  have hE3 := PLaplace.eLpNorm_eq_integral hp0 hmF fun y => PLaplace.len_nonneg _
  rw [hE2] at hE1
  rw [hE3] at hSb
  have hLF0 : 0 ≤ ∫ y in (Ω : Set (Fin n → ℝ)), len (η y • (deriv Fw (v y) • G y) +
      (Fw ∘ v) y • fun i => fderiv ℝ η y (Pi.single i 1)) ^ p :=
    integral_nonneg fun y => Real.rpow_nonneg (PLaplace.len_nonneg _) _
  have hmain := hE1.trans hSb
  rw [← ENNReal.ofReal_mul hCS.le, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hCS.le (Real.rpow_nonneg hLF0 _))] at hmain
  have hv0B' : ∀ᵐ y ∂(volume.restrict (euclidBall x ρ' : Set (Fin n → ℝ))), 0 ≤ v y :=
    ae_restrict_of_ae_restrict_of_subset hBsub hv0
  have hexpo : d / p * ((n : ℝ) * p / ((n : ℝ) - p)) = d * ((n : ℝ) / ((n : ℝ) - p)) := by
    field_simp
  have hcongr : (fun y => (Fw ∘ v) y ^ ((n : ℝ) * p / ((n : ℝ) - p)))
      =ᵐ[volume.restrict (euclidBall x ρ' : Set (Fin n → ℝ))]
      fun y => (v y + δ) ^ (d * ((n : ℝ) / ((n : ℝ) - p))) := by
    filter_upwards [hv0B'] with y hy
    change Fw (v y) ^ ((n : ℝ) * p / ((n : ℝ) - p)) = (v y + δ) ^ (d * ((n : ℝ) / ((n : ℝ) - p)))
    rw [hFwv _ hy, ← Real.rpow_mul (by linarith), hexpo]
  have hint' : IntegrableOn (fun y => (v y + δ) ^ (d * ((n : ℝ) / ((n : ℝ) - p))))
      (euclidBall x ρ' : Set (Fin n → ℝ)) := by
    have h := hmS'.integrable_norm_rpow (ENNReal.ofReal_pos.2 hps0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hps0.le] at h
    refine Integrable.congr h ?_
    filter_upwards [hv0B'] with y hy
    change ‖Fw (v y)‖ ^ ((n : ℝ) * p / ((n : ℝ) - p)) =
      (v y + δ) ^ (d * ((n : ℝ) / ((n : ℝ) - p)))
    rw [Real.norm_of_nonneg (hFwpos (v y)).le, hFwv _ hy, ← Real.rpow_mul (by linarith), hexpo]
  rw [integral_congr_ae hcongr] at hmain
  have hI0 : 0 ≤ ∫ y in (euclidBall x ρ : Set (Fin n → ℝ)), (v y + δ) ^ d :=
    integral_nonneg_of_ae (hv0Bρ.mono fun y hy => Real.rpow_nonneg (by linarith) _)
  have hI'0 : 0 ≤ ∫ y in (euclidBall x ρ' : Set (Fin n → ℝ)),
      (v y + δ) ^ (d * ((n : ℝ) / ((n : ℝ) - p))) :=
    integral_nonneg_of_ae (hv0B'.mono fun y hy => Real.rpow_nonneg (by linarith) _)
  have hbound : (∫ y in (Ω : Set (Fin n → ℝ)), len (η y • (deriv Fw (v y) • G y) +
      (Fw ∘ v) y • fun i => fderiv ℝ η y (Pi.single i 1)) ^ p) ≤
      c0 * (2 * M / (ρ - ρ')) ^ p * ∫ y in (euclidBall x ρ : Set (Fin n → ℝ)), (v y + δ) ^ d := by
    calc _ ≤ _ := hI1
      _ ≤ c0 * ((2 * M / (ρ - ρ')) ^ p *
            ∫ y in (euclidBall x ρ : Set (Fin n → ℝ)), (v y + δ) ^ d) :=
          mul_le_mul_of_nonneg_left hI2 hc00.le
      _ = _ := by ring
  have H : (∫ y in (euclidBall x ρ' : Set (Fin n → ℝ)),
      (v y + δ) ^ (d * ((n : ℝ) / ((n : ℝ) - p)))) ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) ≤
      CS * (c0 * (2 * M / (ρ - ρ')) ^ p *
        ∫ y in (euclidBall x ρ : Set (Fin n → ℝ)), (v y + δ) ^ d) ^ (1 / p) :=
    hmain.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLF0 hbound (by positivity))
      hCS.le)
  exact ⟨hint', Z5_scale hp0 hpn hd0 hCS.le hc00.le (by positivity) hI0 hI'0 hr hl hlr H⟩

/-! ### Finitely many steps -/

/-- The iteration: with `s_k = s₀ χ^k`, `χ = n/(n-p)`, radii `ρ_k = 3r/2 - k r/(2(j+1))` and
every input exponent `s_k`, `k < j`, below `p - 1`, for `k ≤ j` the power `U^(s_k)` is
integrable on `B(x, ρ_k)` and
`(r^{-n} ∫_{B(x,ρ_k)} U^(s_k))^(1/s_k) ≤ C (r^{-n} ∫_{B(x,3r/2)} U^(s₀))^(1/s₀)`. -/
theorem Z5_iter {n : ℕ} (hn : 2 ≤ n) {p κ : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hκ0 : 0 < κ)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀p : s₀ ≤ p) (j : ℕ)
    (hj : ∀ k < j, s₀ * ((n : ℝ) / ((n : ℝ) - p)) ^ k < p - 1) :
    ∀ k ≤ j, ∃ C : ℝ, 0 < C ∧ ∀ (Ω : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      (∀ᵐ y ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
        ν * len ξ ^ p ≤ dot (b y ξ) ξ ∧ len (b y ξ) ≤ κ * ν * len ξ ^ (p - 1)) →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), IsSupersolution Ω p b v G →
      (∀ᵐ y ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ v y) → ∀ δ : ℝ, 0 < δ →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
        {y | len (y - x) ≤ 3 / 2 * r} ⊆ (Ω : Set (Fin n → ℝ)) →
        IntegrableOn (fun y => (v y + δ) ^ (s₀ * ((n : ℝ) / ((n : ℝ) - p)) ^ k))
            (euclidBall x (3 / 2 * r - (k : ℝ) * r / (2 * ((j : ℝ) + 1))) :
              Set (Fin n → ℝ)) ∧
          ((r ^ n)⁻¹ * ∫ y in (euclidBall x (3 / 2 * r - (k : ℝ) * r / (2 * ((j : ℝ) + 1))) :
              Set (Fin n → ℝ)), (v y + δ) ^ (s₀ * ((n : ℝ) / ((n : ℝ) - p)) ^ k)) ^
              (1 / (s₀ * ((n : ℝ) / ((n : ℝ) - p)) ^ k)) ≤
            C * ((r ^ n)⁻¹ * ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
              (v y + δ) ^ s₀) ^ (1 / s₀) := by
  have hp0 : 0 < p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnp : 0 < (n : ℝ) - p := by linarith
  have hχ0 : 0 < (n : ℝ) / ((n : ℝ) - p) := div_pos hn0 hnp
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, one_pos, ?_⟩
    intro Ω b ν hν hstr v G hsup hv0 δ hδ x r hr hΩ
    simp only [CharP.cast_eq_zero, zero_mul, zero_div, sub_zero, pow_zero,
      mul_one, one_mul]
    refine ⟨?_, le_rfl⟩
    obtain ⟨hp1', hvG, -⟩ := hsup
    have hB : (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) ⊆ {y | len (y - x) ≤ 3 / 2 * r} :=
      fun y hy => le_of_lt (PLaplace.mem_euclidBall_iff.1 hy)
    have hvK := PLaplace.memLp_of_isCompact hvG.1 (PLaplace.isCompact_euclidClosedBall x (3 / 2
        * r)) hΩ
    exact PLaplace.integrableOn_rpow (PLaplace.volume_euclidBall_lt_top x (by positivity)).ne
        hp0 hs₀.le
      hs₀p hδ (hvK.mono_measure (Measure.restrict_mono hB le_rfl))
      (ae_restrict_of_ae_restrict_of_subset (hB.trans hΩ) hv0)
  | succ k ih =>
    intro hk
    have hkj : k < j := hk
    obtain ⟨C, hC, hCk⟩ := ih hkj.le
    have hl : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) := by positivity
    obtain ⟨K, hK, hstep⟩ := Z5_step hn hp1 hpn hκ0
      (d := s₀ * ((n : ℝ) / ((n : ℝ) - p)) ^ k) (by positivity) (hj k hkj) hl
    refine ⟨K * C, mul_pos hK hC, ?_⟩
    intro Ω b ν hν hstr v G hsup hv0 δ hδ x r hr hΩ
    obtain ⟨-, hb⟩ := hCk Ω b ν hν hstr v G hsup hv0 δ hδ x r hr hΩ
    have hkj' : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkj
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hfrac : ((k : ℝ) + 1) * r / (2 * ((j : ℝ) + 1)) ≤ r / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hρ1 : 0 < 3 / 2 * r - ((k + 1 : ℕ) : ℝ) * r / (2 * ((j : ℝ) + 1)) := by
      push_cast
      linarith
    have hgap : 1 / (2 * ((j : ℝ) + 1)) * r ≤
        (3 / 2 * r - (k : ℝ) * r / (2 * ((j : ℝ) + 1))) -
          (3 / 2 * r - ((k + 1 : ℕ) : ℝ) * r / (2 * ((j : ℝ) + 1))) := by
      push_cast
      apply le_of_eq
      field_simp
      ring
    have hball : {y | len (y - x) ≤ 3 / 2 * r - (k : ℝ) * r / (2 * ((j : ℝ) + 1))} ⊆
        (Ω : Set (Fin n → ℝ)) := fun y hy => hΩ (show len (y - x) ≤ 3 / 2 * r by
          have hy' : len (y - x) ≤ 3 / 2 * r - (k : ℝ) * r / (2 * ((j : ℝ) + 1)) := hy
          have : 0 ≤ (k : ℝ) * r / (2 * ((j : ℝ) + 1)) := by positivity
          linarith)
    obtain ⟨hi', hb'⟩ := hstep Ω b ν hν hstr v G hsup hv0 δ hδ x r _ _ hr hρ1 hgap hball
    have e : s₀ * ((n : ℝ) / ((n : ℝ) - p)) ^ k * ((n : ℝ) / ((n : ℝ) - p)) =
        s₀ * ((n : ℝ) / ((n : ℝ) - p)) ^ (k + 1) := by
      rw [pow_succ]
      ring
    rw [e] at hi' hb'
    refine ⟨hi', hb'.trans ?_⟩
    calc K * ((r ^ n)⁻¹ * ∫ y in (euclidBall x (3 / 2 * r - (k : ℝ) * r / (2 * ((j : ℝ) + 1))) :
            Set (Fin n → ℝ)), (v y + δ) ^ (s₀ * ((n : ℝ) / ((n : ℝ) - p)) ^ k)) ^
            (1 / (s₀ * ((n : ℝ) / ((n : ℝ) - p)) ^ k))
        ≤ K * (C * ((r ^ n)⁻¹ * ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
            (v y + δ) ^ s₀) ^ (1 / s₀)) := mul_le_mul_of_nonneg_left hb hK.le
      _ = K * C * ((r ^ n)⁻¹ * ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
            (v y + δ) ^ s₀) ^ (1 / s₀) := by ring

/-- Jensen's inequality for power means on a set of finite positive measure: for `0 < s ≤ t`
and `f ≥ 0`, `(⨍_S f^s)^(1/s) ≤ (⨍_S f^t)^(1/t)`. -/
theorem Z5_jensen {n : ℕ} {S : Set (Fin n → ℝ)} (h0 : volume S ≠ 0) (hS : volume S ≠ ⊤)
    {f : (Fin n → ℝ) → ℝ} (hf0 : ∀ᵐ y ∂(volume.restrict S), 0 ≤ f y) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (hfs : IntegrableOn (fun y => f y ^ s) S)
    (hft : IntegrableOn (fun y => f y ^ t) S) :
    (⨍ y in S, f y ^ s) ^ (1 / s) ≤ (⨍ y in S, f y ^ t) ^ (1 / t) := by
  have ht : 0 < t := by linarith
  have hts : 1 ≤ t / s := by rw [le_div_iff₀ hs]; linarith
  have hg : ConvexOn ℝ (Set.Ici 0) fun x : ℝ => x ^ (t / s) := convexOn_rpow hts
  have hgc : ContinuousOn (fun x : ℝ => x ^ (t / s)) (Set.Ici 0) :=
    (Real.continuous_rpow_const (by linarith)).continuousOn
  have hcomp : (fun y => (fun x : ℝ => x ^ (t / s)) (f y ^ s)) =ᵐ[volume.restrict S]
      fun y => f y ^ t := by
    filter_upwards [hf0] with y hy
    change (f y ^ s) ^ (t / s) = f y ^ t
    rw [← Real.rpow_mul hy, mul_div_cancel₀ _ hs.ne']
  have key := hg.map_set_average_le hgc isClosed_Ici h0 hS
    (hf0.mono fun y hy => Set.mem_Ici.2 (Real.rpow_nonneg hy s)) hfs
    (Integrable.congr hft hcomp.symm)
  have havg : ⨍ y in S, (fun x : ℝ => x ^ (t / s)) (f y ^ s) = ⨍ y in S, f y ^ t :=
    average_congr hcomp
  have key' : (⨍ y in S, f y ^ s) ^ (t / s) ≤ ⨍ y in S, f y ^ t := key.trans_eq havg
  have hA0 : 0 ≤ ⨍ y in S, f y ^ s := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg_of_ae (hf0.mono fun y hy => Real.rpow_nonneg hy s))
  calc (⨍ y in S, f y ^ s) ^ (1 / s) = ((⨍ y in S, f y ^ s) ^ (t / s)) ^ (1 / t) := by
        rw [← Real.rpow_mul hA0]
        congr 1
        field_simp
    _ ≤ (⨍ y in S, f y ^ t) ^ (1 / t) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) key' (by positivity)

end Z5Helpers

/-- Moser iteration for positive powers below the critical exponent: for `0 < p₀ ≤ 1` and
`0 < q < n(p-1)/(n-p)` there is `C ≥ 1` such that for every structural field on `Q`, ball
`B(x, 2r) ≤ Q`, nonnegative weak supersolution `v` in `B(x, 2r)` and `δ > 0`, `(v + δ)^q` is
integrable on `B(x, r)` and
`(⨍_{B(x, r)} (v + δ)^q)^(1/q) ≤ C (⨍_{B(x, 3r/2)} (v + δ)^p₀)^(1/p₀)`. -/
theorem rpow_mean_le_rpow_mean (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ)
    {p₀ q : ℝ} (hp₀ : 0 < p₀ ∧ p₀ ≤ 1) (hq : 0 < q ∧ q < (n : ℝ) * (p - 1) / ((n : ℝ) - p)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → euclidBall x (2 * r) ≤ Q →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        IsSupersolution (euclidBall x (2 * r)) p b v G →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ v y) →
        ∀ δ : ℝ, 0 < δ →
          IntegrableOn (fun y => (v y + δ) ^ q) (euclidBall x r : Set (Fin n → ℝ)) volume ∧
          (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), (v y + δ) ^ q) ^ (1 / q) ≤
            C * (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀) ^ (1 / p₀)
                := by
  obtain ⟨hp2, hpn⟩ := hp
  obtain ⟨hp₀0, hp₀1⟩ := hp₀
  obtain ⟨hq0, hqT⟩ := hq
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnp : 0 < (n : ℝ) - p := by linarith
  have hn2 : 2 ≤ n := by
    have h : (2 : ℝ) < n := by linarith
    exact_mod_cast h.le
  have hn1 : 1 ≤ n := by omega
  have hκ0 : 0 < κ := by linarith
  have hχ1 : 1 < (n : ℝ) / ((n : ℝ) - p) := by
    rw [one_lt_div hnp]
    linarith
  have hχ0 : 0 < (n : ℝ) / ((n : ℝ) - p) := by linarith
  -- the number of steps and the starting exponent `s₀ = q / χ^j ≤ p₀`
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (q / p₀) hχ1
  have hχj : 0 < ((n : ℝ) / ((n : ℝ) - p)) ^ j := pow_pos hχ0 j
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℝ, s = q / ((n : ℝ) / ((n : ℝ) - p)) ^ j := ⟨_, rfl⟩
  have hs₀0 : 0 < s₀ := by rw [hs₀]; positivity
  have hs₀p₀ : s₀ ≤ p₀ := by
    rw [hs₀, div_le_iff₀ hχj]
    rw [div_lt_iff₀ hp₀0] at hj
    linarith
  have hs₀p : s₀ ≤ p := by linarith
  have hs₀q : s₀ * ((n : ℝ) / ((n : ℝ) - p)) ^ j = q := by
    rw [hs₀, div_mul_cancel₀ _ hχj.ne']
  have hqχ : q / ((n : ℝ) / ((n : ℝ) - p)) < p - 1 := by
    rw [div_lt_iff₀ hχ0]
    have e : (n : ℝ) * (p - 1) / ((n : ℝ) - p) = (p - 1) * ((n : ℝ) / ((n : ℝ) - p)) := by
      ring
    linarith
  have hjk : ∀ k < j, s₀ * ((n : ℝ) / ((n : ℝ) - p)) ^ k < p - 1 := by
    intro k hk
    have h1 : ((n : ℝ) / ((n : ℝ) - p)) ^ k * ((n : ℝ) / ((n : ℝ) - p)) ≤
        ((n : ℝ) / ((n : ℝ) - p)) ^ j := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hχ1.le hk
    have h2 : s₀ * ((n : ℝ) / ((n : ℝ) - p)) ^ k ≤ q / ((n : ℝ) / ((n : ℝ) - p)) := by
      rw [le_div_iff₀ hχ0, ← hs₀q, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hs₀0.le
    linarith
  obtain ⟨C, hC, hCj⟩ := Z5_iter hn2 hp1 hpn hκ0 hs₀0 hs₀p j hjk j le_rfl
  -- the constant
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = ((2 / (n : ℝ)) ^ n)⁻¹ ^ (1 / q) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c = ((3 : ℝ) ^ n) ^ (1 / s₀) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  refine ⟨max 1 (c₁ * C * c₂), le_max_left _ _, ?_⟩
  intro Q b ν hν hS x r hr hBQ v G hsup hv0 δ hδ
  have hBQ' : (euclidBall x (2 * r) : Set (Fin n → ℝ)) ⊆ Q := hBQ
  have hstr : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))),
      ∀ ξ : Fin n → ℝ, ν * len ξ ^ p ≤ dot (b y ξ) ξ ∧ len (b y ξ) ≤ κ * ν * len ξ ^ (p - 1) :=
    ae_restrict_of_ae_restrict_of_subset hBQ' hS.2.2
  have hΩ : {y | len (y - x) ≤ 3 / 2 * r} ⊆ (euclidBall x (2 * r) : Set (Fin n → ℝ)) :=
    fun y hy => PLaplace.mem_euclidBall_iff.2 (lt_of_le_of_lt hy (by linarith))
  obtain ⟨hint, hbd⟩ := hCj _ b ν hν hstr v G hsup hv0 δ hδ x r hr hΩ
  rw [hs₀q] at hint hbd
  -- the last radius `ρ_j ≥ r`
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjr : 0 ≤ (j : ℝ) * r / (2 * ((j : ℝ) + 1)) := by positivity
  have hρj : r ≤ 3 / 2 * r - (j : ℝ) * r / (2 * ((j : ℝ) + 1)) := by
    have : (j : ℝ) * r / (2 * ((j : ℝ) + 1)) ≤ r / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hBr : (euclidBall x r : Set (Fin n → ℝ)) ⊆
      euclidBall x (3 / 2 * r - (j : ℝ) * r / (2 * ((j : ℝ) + 1))) := fun y hy =>
    PLaplace.mem_euclidBall_iff.2 (lt_of_lt_of_le (PLaplace.mem_euclidBall_iff.1 hy) hρj)
  have hBjΩ : (euclidBall x (3 / 2 * r - (j : ℝ) * r / (2 * ((j : ℝ) + 1))) :
      Set (Fin n → ℝ)) ⊆ euclidBall x (2 * r) := fun y hy =>
    PLaplace.mem_euclidBall_iff.2 (lt_of_lt_of_le (PLaplace.mem_euclidBall_iff.1 hy) (by linarith))
  refine ⟨hint.mono_set hBr, ?_⟩
  -- the inner mean
  have hv0j := ae_restrict_of_ae_restrict_of_subset hBjΩ hv0
  have hv0r := ae_restrict_of_ae_restrict_of_subset (hBr.trans hBjΩ) hv0
  have hIj : (∫ y in (euclidBall x r : Set (Fin n → ℝ)), (v y + δ) ^ q) ≤
      ∫ y in (euclidBall x (3 / 2 * r - (j : ℝ) * r / (2 * ((j : ℝ) + 1))) :
        Set (Fin n → ℝ)), (v y + δ) ^ q :=
    setIntegral_mono_set hint (hv0j.mono fun y hy => Real.rpow_nonneg (by linarith) _)
      hBr.eventuallyLE
  have hIr0 : 0 ≤ ∫ y in (euclidBall x r : Set (Fin n → ℝ)), (v y + δ) ^ q :=
    integral_nonneg_of_ae (hv0r.mono fun y hy => Real.rpow_nonneg (by linarith) _)
  have hIj0 : 0 ≤ ∫ y in (euclidBall x (3 / 2 * r - (j : ℝ) * r / (2 * ((j : ℝ) + 1))) :
      Set (Fin n → ℝ)), (v y + δ) ^ q :=
    integral_nonneg_of_ae (hv0j.mono fun y hy => Real.rpow_nonneg (by linarith) _)
  have hvolr := PLaplace.real_volume_euclidBall_ge hn1 x hr
  have hvolr0 : 0 < (2 * (r / n)) ^ n := by positivity
  have hrn : 0 < r ^ n := by positivity
  have hAr : ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), (v y + δ) ^ q ≤
      ((2 / (n : ℝ)) ^ n)⁻¹ * ((r ^ n)⁻¹ *
        ∫ y in (euclidBall x (3 / 2 * r - (j : ℝ) * r / (2 * ((j : ℝ) + 1))) :
          Set (Fin n → ℝ)), (v y + δ) ^ q) := by
    rw [setAverage_eq, smul_eq_mul]
    calc (volume.real (euclidBall x r : Set (Fin n → ℝ)))⁻¹ *
          ∫ y in (euclidBall x r : Set (Fin n → ℝ)), (v y + δ) ^ q
        ≤ ((2 * (r / n)) ^ n)⁻¹ *
          ∫ y in (euclidBall x (3 / 2 * r - (j : ℝ) * r / (2 * ((j : ℝ) + 1))) :
            Set (Fin n → ℝ)), (v y + δ) ^ q :=
          mul_le_mul (inv_anti₀ hvolr0 hvolr) hIj hIr0 (inv_nonneg.2 hvolr0.le)
      _ = _ := by
          rw [show 2 * (r / (n : ℝ)) = 2 / n * r by ring, mul_pow, mul_inv]
          ring
  have hAr0 : 0 ≤ ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), (v y + δ) ^ q := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) hIr0
  have hrIj0 : 0 ≤ (r ^ n)⁻¹ *
      ∫ y in (euclidBall x (3 / 2 * r - (j : ℝ) * r / (2 * ((j : ℝ) + 1))) :
        Set (Fin n → ℝ)), (v y + δ) ^ q := mul_nonneg (inv_nonneg.2 hrn.le) hIj0
  have step1 : (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), (v y + δ) ^ q) ^ (1 / q) ≤
      c₁ * ((r ^ n)⁻¹ *
        ∫ y in (euclidBall x (3 / 2 * r - (j : ℝ) * r / (2 * ((j : ℝ) + 1))) :
          Set (Fin n → ℝ)), (v y + δ) ^ q) ^ (1 / q) := by
    rw [hc₁, ← Real.mul_rpow (by positivity) hrIj0]
    exact Real.rpow_le_rpow hAr0 hAr (by positivity)
  -- the outer mean
  have hr32 : 0 < 3 / 2 * r := by positivity
  have hB32 : (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) ⊆ {y | len (y - x) ≤ 3 / 2 * r} :=
    fun y hy => le_of_lt (PLaplace.mem_euclidBall_iff.1 hy)
  obtain ⟨hp1', hvG, -⟩ := hsup
  have hvK := PLaplace.memLp_of_isCompact hvG.1 (PLaplace.isCompact_euclidClosedBall x (3 / 2 *
      r)) hΩ
  have hvB := hvK.mono_measure (Measure.restrict_mono hB32 le_rfl)
  have hv0B := ae_restrict_of_ae_restrict_of_subset (hB32.trans hΩ) hv0
  have hfin := (PLaplace.volume_euclidBall_lt_top x hr32).ne
  have hi_s := PLaplace.integrableOn_rpow hfin hp0 hs₀0.le hs₀p hδ hvB hv0B
  have hi_p := PLaplace.integrableOn_rpow hfin hp0 hp₀0.le (by linarith) hδ hvB hv0B
  have hvol32 := PLaplace.real_volume_euclidBall_le x hr32
  have hvol32pos : 0 < volume.real (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) :=
    lt_of_lt_of_le (by positivity) (PLaplace.real_volume_euclidBall_ge hn1 x hr32)
  have hI0 : 0 ≤ ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ s₀ :=
    integral_nonneg_of_ae (hv0B.mono fun y hy => Real.rpow_nonneg (by linarith) _)
  have hA0 : ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ s₀ =
      (volume.real (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)))⁻¹ *
        ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ s₀ := by
    rw [setAverage_eq, smul_eq_mul]
  have hA00 : 0 ≤ ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ s₀ := by
    rw [hA0]
    exact mul_nonneg (inv_nonneg.2 hvol32pos.le) hI0
  have step3 : (r ^ n)⁻¹ * ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
      (v y + δ) ^ s₀ ≤
      3 ^ n * ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ s₀ := by
    have e : (∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ s₀) =
        volume.real (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) *
          ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ s₀ := by
      rw [hA0, ← mul_assoc, mul_inv_cancel₀ hvol32pos.ne', one_mul]
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hA00
    rw [inv_mul_le_iff₀ hrn]
    calc volume.real (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) ≤ (2 * (3 / 2 * r)) ^ n :=
          hvol32
      _ = r ^ n * 3 ^ n := by
          rw [show 2 * (3 / 2 * r) = 3 * r by ring, mul_pow]
          ring
  have hvolB0 : volume (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) ≠ 0 := by
    intro h0
    have h := hvol32pos
    rw [measureReal_def, h0, ENNReal.toReal_zero] at h
    exact lt_irrefl _ h
  have hJ : (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ s₀) ^ (1 / s₀) ≤
      (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀) ^ (1 / p₀) :=
    Z5_jensen (f := fun y => v y + δ) hvolB0 hfin
      (hv0B.mono fun y hy => (by linarith : (0 : ℝ) ≤ v y + δ)) hs₀0 hs₀p₀ hi_s hi_p
  have step4 : ((r ^ n)⁻¹ * ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
      (v y + δ) ^ s₀) ^ (1 / s₀) ≤
      c₂ * (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀) ^ (1 / p₀) := by
    calc ((r ^ n)⁻¹ * ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
          (v y + δ) ^ s₀) ^ (1 / s₀)
        ≤ (3 ^ n * ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
            (v y + δ) ^ s₀) ^ (1 / s₀) :=
          Real.rpow_le_rpow (mul_nonneg (inv_nonneg.2 hrn.le) hI0) step3 (by positivity)
      _ = c₂ * (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
            (v y + δ) ^ s₀) ^ (1 / s₀) := by
          rw [hc₂, Real.mul_rpow (by positivity) hA00]
      _ ≤ c₂ * (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
            (v y + δ) ^ p₀) ^ (1 / p₀) := mul_le_mul_of_nonneg_left hJ hc₂0
  have hP0 : 0 ≤ (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
      (v y + δ) ^ p₀) ^ (1 / p₀) := by
    refine Real.rpow_nonneg ?_ _
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg_of_ae (hv0B.mono fun y hy => Real.rpow_nonneg (by linarith) _))
  calc (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), (v y + δ) ^ q) ^ (1 / q)
      ≤ c₁ * ((r ^ n)⁻¹ *
        ∫ y in (euclidBall x (3 / 2 * r - (j : ℝ) * r / (2 * ((j : ℝ) + 1))) :
          Set (Fin n → ℝ)), (v y + δ) ^ q) ^ (1 / q) := step1
    _ ≤ c₁ * (C * ((r ^ n)⁻¹ * ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
          (v y + δ) ^ s₀) ^ (1 / s₀)) := mul_le_mul_of_nonneg_left hbd hc₁0
    _ ≤ c₁ * (C * (c₂ * (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
          (v y + δ) ^ p₀) ^ (1 / p₀))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left step4 hC.le) hc₁0
    _ = c₁ * C * c₂ * (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
          (v y + δ) ^ p₀) ^ (1 / p₀) := by ring
    _ ≤ max 1 (c₁ * C * c₂) * (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
          (v y + δ) ^ p₀) ^ (1 / p₀) := mul_le_mul_of_nonneg_right (le_max_right _ _) hP0

end PLaplace.Positive

end
