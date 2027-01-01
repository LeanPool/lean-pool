/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Paper.Prelim.Ramps
import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Tail: Test Identity Cutoff -/

public section

open Filter MeasureTheory Set Topology

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]

private theorem constant_tails {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h)
    (hc : HasCompactSupport (deriv h)) {hp hm : ℝ}
    (htp : Tendsto h atTop (𝓝 hp)) (htm : Tendsto h atBot (𝓝 hm)) :
    ∃ k : ℝ, 0 < k ∧ (∀ t, k ≤ t → h t = hp) ∧ (∀ t, t ≤ -k → h t = hm) := by
  obtain ⟨C, hC⟩ := hc.isCompact.isBounded.exists_norm_le
  let k := |C| + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hz (t : ℝ) (ht : k ≤ |t|) : deriv h t = 0 := by
    refine image_eq_zero_of_notMem_tsupport ?_
    intro ht'
    have h := hC t ht'
    rw [Real.norm_eq_abs] at h
    dsimp [k] at ht
    linarith [le_abs_self C]
  have heq (a b : ℝ) (hseg : ∀ t ∈ uIcc a b, k ≤ |t|) : h b = h a := by
    have hab := hL.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)
    have hzero : (∫ t in a..b, deriv h t) = 0 := by
      rw [intervalIntegral.integral_congr (fun t ht => hz t (hseg t ht))]
      exact intervalIntegral.integral_zero
    have hh := hab.integral_deriv_eq_sub
    linarith only [hh, hzero]
  have hr (t : ℝ) (ht : k ≤ t) : h t = h k := by
    apply heq
    rw [uIcc_of_le ht]
    exact fun s hs => hs.1.trans (le_abs_self s)
  have hl (t : ℝ) (ht : t ≤ -k) : h t = h (-k) := by
    apply heq
    rw [uIcc_comm, uIcc_of_le ht]
    exact fun s hs => by linarith only [hs.2, neg_le_abs s]
  have er : h k = hp := tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun t ht => (hr t ht).symm)) htp
  have el : h (-k) = hm := tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_le_atBot (-k)).mono fun t ht => (hl t ht).symm)) htm
  exact ⟨k, hk, fun t ht => (hr t ht).trans er, fun t ht => (hl t ht).trans el⟩
private theorem tendsto_norm_of_power {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
    {v : ι → E} {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun j => ‖v j‖ ^ r) l (𝓝 0)) : Tendsto v l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc := (Real.continuous_rpow_const (q := r⁻¹) (inv_nonneg.mpr hr.le)).tendsto (0 : ℝ)
  rw [Real.zero_rpow (inv_ne_zero hr.ne')] at hc
  exact (hc.comp h).congr fun j => Real.rpow_rpow_inv (norm_nonneg _) hr.ne'
private theorem vanishing_ramps (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hp : 1 < p)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {σ C : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hRampBound : ∀ (κ ℓ : ℝ) (hℓ : 0 < ℓ) (s : ℝ), |ramp κ ℓ hℓ s| ≤ 1)
    (hu : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hB : ∀ N : ℝ, 1 ≤ N →
      ∫⁻ x in {x | N < |u x| ∧ |u x| < 2 * N}, ENNReal.ofReal (len (G x) ^ p)
        ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (C * N))
    {N : ℕ → ℝ} (hN₁ : ∀ j, 1 ≤ N j) (hN : Tendsto N atTop atTop)
    {v : ℕ → SobolevSpace Ω p}
    (hv : ∀ j, (v j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => ramp (N j) (N j) (zero_lt_one.trans_le (hN₁ j)) (σ * u x))
    (hg : ∀ j, (fun x => WithLp.ofLp ((v j).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => (σ * (N j)⁻¹) • {x | N j < σ * u x ∧ σ * u x < N j + N j}.indicator G x) :
    Tendsto v atTop (𝓝 0) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hvzero : Tendsto (fun j => (v j).value) atTop (𝓝 0) := by
    apply tendsto_norm_of_power hp₀
    simp_rw [← integral_Lp_norm_rpow]
    have h : Tendsto (fun j => ∫ x, ‖(v j).value x‖ ^ p ∂m) atTop (𝓝 (∫ _, (0 : ℝ) ∂m)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun j => ?_)
        (integrable_const _) (fun j => ?_) ?_
      · exact (Real.continuous_rpow_const hp₀.le).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _).norm
      · filter_upwards [hv j] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hx]
        exact Real.rpow_le_one (norm_nonneg _) (hRampBound _ _ _ _) hp₀.le
      · filter_upwards [ae_all_iff.2 hv] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_atTop.1 hN) (σ * u x)] with j hj
        rw [hx j, (ramp_spec _ _ _).1 _ hj, norm_zero, Real.zero_rpow hp₀.ne']
    simpa only [integral_zero] using h
  have hgzero : Tendsto (fun j => (v j).grad) atTop (𝓝 0) := by
    apply tendsto_norm_of_power hp₀
    have hbound (j : ℕ) : ‖(v j).grad‖ ^ p ≤ max C 0 * (N j) ^ (1 - p) := by
      let S := {x | N j < σ * u x ∧ σ * u x < N j + N j}
      have hNpos : 0 < N j := zero_lt_one.trans_le (hN₁ j)
      have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hS : S ⊆ {x | N j < |u x| ∧ |u x| < 2 * N j} := by
        intro x hx
        change N j < σ * u x ∧ σ * u x < N j + N j at hx
        change N j < |u x| ∧ |u x| < 2 * N j
        rcases hσ with rfl | rfl
        · simp only [one_mul] at hx
          simpa only [abs_of_pos (hNpos.trans hx.1), two_mul] using hx
        · simp only [neg_mul, one_mul] at hx
          simpa only [abs_of_neg (by linarith [hx.1] : u x < 0), two_mul] using hx
      have hGnorm : ENNReal.ofReal (‖(v j).grad‖ ^ p) =
          ENNReal.ofReal ((N j)⁻¹ ^ p) * ∫⁻ x, ENNReal.ofReal (len (S.indicator G x) ^ p) ∂m := by
        rw [ofReal_Lp_norm_rpow Fact.out (v j).grad]
        have hfun : (fun x => ‖(v j).grad x‖ₑ ^ p) =ᵐ[m] (fun x =>
            ENNReal.ofReal ((N j)⁻¹ ^ p) * ENNReal.ofReal (len (S.indicator G x) ^ p)) := by
          filter_upwards [hg j] with x hx
          rw [← ofReal_norm, norm_ofLp_eq_len, hx, len_smul, abs_mul, hσabs, one_mul,
            abs_of_pos (inv_pos.mpr hNpos)]
          change ENNReal.ofReal ((N j)⁻¹ * len (S.indicator G x)) ^ p = _
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.mpr hNpos.le)
            (len_nonneg (S.indicator G x))) hp₀.le, Real.mul_rpow (inv_nonneg.mpr hNpos.le)
            (len_nonneg (S.indicator G x)), ENNReal.ofReal_mul (by positivity)]
        rw [lintegral_congr_ae hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hSmeas : NullMeasurableSet S m :=
        (nullMeasurableSet_lt aemeasurable_const (aemeasurable_const.mul hu)).inter
          (nullMeasurableSet_lt (aemeasurable_const.mul hu) aemeasurable_const)
      have hsint : ∫⁻ x, ENNReal.ofReal (len (S.indicator G x) ^ p) ∂m =
          ∫⁻ x in S, ENNReal.ofReal (len (G x) ^ p) ∂m := by
        rw [← lintegral_indicator₀ hSmeas]
        exact lintegral_congr fun x => by
          by_cases hx : x ∈ S
          · simp only [indicator_of_mem hx]
          · simp only [indicator_of_notMem hx, len_zero, Real.zero_rpow hp₀.ne',
              ENNReal.ofReal_zero]
      have hle : ENNReal.ofReal (‖(v j).grad‖ ^ p) ≤ ENNReal.ofReal
          ((N j)⁻¹ ^ p * (max C 0 * N j)) := by
        rw [hGnorm, hsint, ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_right ((lintegral_mono' (Measure.restrict_mono hS le_rfl) le_rfl).trans
          ((hB _ (hN₁ j)).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hNpos.le)))) _
      have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
      simpa only [Real.inv_rpow hNpos.le, mul_left_comm _ (max C 0),
        ← Real.rpow_neg hNpos.le, ← Real.rpow_add_one hNpos.ne', sub_eq_add_neg, add_comm (-p)]
            using h'
    have hlim : Tendsto (fun j => max C 0 * (N j) ^ (1 - p)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp hN |>.const_mul (max C 0)
      simpa only [neg_sub, mul_zero, Function.comp_apply] using h
    exact squeeze_zero (fun _ => Real.rpow_nonneg (norm_nonneg _) _) hbound hlim
  exact tendsto_of_sobolev_components hvzero hgzero

private noncomputable abbrev tailVolume (Ω : TopologicalSpace.Opens (Fin n → ℝ)) : Measure (Fin
    n → ℝ) :=
  volume.restrict (Ω : Set (Fin n → ℝ))

private noncomputable abbrev signedRamp (κ ℓ : ℝ) (hℓ : 0 < ℓ) (σ : ℝ) : ℝ → ℝ :=
  fun s => ramp κ ℓ hℓ (σ * s)

private theorem isLipc_cutoff {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h)
    {hplus hminus k N : ℝ} (hk : k ≤ N) (hN : 0 < N)
    (hhp : ∀ t, k ≤ t → h t = hplus) (hhm : ∀ t, t ≤ -k → h t = hminus)
    (hRampLipschitz : ∀ (κ ℓ : ℝ) (hℓ : 0 < ℓ) (σ : ℝ),
      ∃ L, LipschitzWith L (fun s => ramp κ ℓ hℓ (σ * s))) :
    IsLipc fun s => h s - hplus * signedRamp N N hN 1 s - hminus * signedRamp N N hN (-1) s := by
  obtain ⟨LP, hLP⟩ := hRampLipschitz N N hN 1
  obtain ⟨LM, hLM⟩ := hRampLipschitz N N hN (-1)
  refine ⟨⟨_, (hL.sub ((lipschitzWith_smul (β := ℝ) hplus).comp hLP)).sub
    ((lipschitzWith_smul (β := ℝ) hminus).comp hLM)⟩, ?_⟩
  refine (isCompact_Icc (a := -(N + N)) (b := N + N)).of_isClosed_subset
    (isClosed_tsupport _) ?_
  apply closure_minimal _ isClosed_Icc
  intro s hs
  obtain ⟨h0, h1, -⟩ := ramp_spec N N hN
  by_contra ht
  apply hs
  have ho : s < -(N + N) ∨ N + N < s := by
    simpa only [mem_Icc, not_and_or, not_le] using ht
  rcases ho with h | h
  · simp only [signedRamp, one_mul, neg_mul]
    rw [hhm s (by linarith), h0 s (by linarith), h1 (-s) (by linarith)]
    ring
  · simp only [signedRamp, one_mul, neg_mul]
    rw [hhp s (by linarith), h1 s h.le, h0 (-s) (by linarith)]
    ring

private theorem tendsto_integral_mul_zero {m : Measure (Fin n → ℝ)} {u D : (Fin n → ℝ) → ℝ}
    (hD : Integrable D m) (q : ℕ → ℝ → ℝ)
    (hqI : ∀ j, Integrable (fun x => q j (u x) * D x) m)
    (hqb : ∀ j s, |q j s| ≤ 1) (hqz : ∀ s, ∀ᶠ j in atTop, q j s = 0) :
    Tendsto (fun j => ∫ x, q j (u x) * D x ∂m) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (fun x => ‖D x‖)
    (f := fun _ => 0) (fun j => (hqI j).1) hD.norm
    (fun j => Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (q j (u x))]
      exact mul_le_of_le_one_left (norm_nonneg _) (hqb j _))
    (Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((hqz (u x)).mono fun j hj => by
        change 0 = q j (u x) * D x
        rw [hj, zero_mul]))
  simpa only [integral_zero] using h

/-- `lem:tail#test-identity`: pass from compact-value tests to the
signed tail identity using convergence of the two one-sided cutoff ramps. -/
theorem lem_tail.test_identity.cutoff_limit {P : Problem} (hΩb : Bornology.IsBounded (Ω : Set
    (Fin n → ℝ)))
    (hp₁ : 1 < p) {u ut₀ φ : (Fin n → ℝ) → ℝ} {G₀ : (Fin n → ℝ) → (Fin n → ℝ)}
    (humeas : AEMeasurable u ((volume.restrict (Ω : Set (Fin n → ℝ)))))
    (hTest : ∀ (h : ℝ → ℝ) (L : NNReal) (k : ℝ), LipschitzWith L h → 0 < k →
      (∀ s, k ≤ s → h s = h k) → (∀ s, s ≤ -k → h s = h (-k)) →
      ∃ w : ↥(P.testSubmodule Ω p), (w : SobolevSpace Ω p).value =ᵐ[(volume.restrict (Ω : Set
          (Fin n → ℝ)))]
        fun x => h (u x) * φ x)
    (hRampJet : ∀ N (hN : 0 < N) σ, σ = 1 ∨ σ = -1 → ∃ v : SobolevSpace Ω p,
      v.value =ᵐ[(volume.restrict (Ω : Set (Fin n → ℝ)))] (fun x => ramp N N hN (σ * u x)) ∧
        (fun x => WithLp.ofLp (v.grad x)) =ᵐ[(volume.restrict (Ω : Set (Fin n → ℝ)))] fun x =>
          (σ * N⁻¹) • {x | N < σ * u x ∧ σ * u x < N + N}.indicator G₀ x)
    (hRampLipschitz : ∀ (κ ℓ : ℝ) (hℓ : 0 < ℓ) (σ : ℝ),
      ∃ L, LipschitzWith L (fun s => ramp κ ℓ hℓ (σ * s)))
    (hRampBound : ∀ (κ ℓ : ℝ) (hℓ : 0 < ℓ) (s : ℝ), |ramp κ ℓ hℓ s| ≤ 1)
    {Cu : ℝ} (hCu : ∀ N : ℝ, 1 ≤ N →
      ∫⁻ x in {x | N < |u x| ∧ |u x| < 2 * N}, ENNReal.ofReal (len (G₀ x) ^ p)
        ∂((volume.restrict (Ω : Set (Fin n → ℝ)))) ≤ ENNReal.ofReal (Cu * N))
    {Cφ : ℝ} (hφbound : ∀ x : ↥(P.carrier Ω), ‖φ x‖ ≤ Cφ)
    (μd₀ : SignedMeasure ↥(P.carrier Ω)) (μp₀ μm₀ : FiniteMeasure ↥(P.carrier Ω))
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (T : SobolevSpace Ω p → ↥(P.testSubmodule Ω p)) (hT : Continuous T) (hTzero : T 0 = 0)
    (hTval : ∀ v, (T v : SobolevSpace Ω p).value =ᵐ[(volume.restrict (Ω : Set (Fin n → ℝ)))] fun
        x => φ x * v.value x)
    (A : ↥(P.testSubmodule Ω p) → (Fin n → ℝ) → ℝ)
    (hA_sub : ∀ v w, A (v - w) =ᵐ[(volume.restrict (Ω : Set (Fin n → ℝ)))] A v - A w)
    (hA_smul : ∀ c v, A (c • v) =ᵐ[(volume.restrict (Ω : Set (Fin n → ℝ)))] fun x => c * A v x)
    (D : (Fin n → ℝ) → ℝ) (hD : Integrable D ((volume.restrict (Ω : Set (Fin n → ℝ)))))
    (E : ℝ → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (hRD : ∀ κ ℓ (hℓ : 0 < ℓ) σ, Integrable
      (fun x => ramp κ ℓ hℓ (σ * u x) * D x) ((volume.restrict (Ω : Set (Fin n → ℝ)))))
    (hRint : ∀ N (hN : 0 < N) σ, σ = 1 ∨ σ = -1 → ∀ {v : SobolevSpace Ω p},
      v.value =ᵐ[(volume.restrict (Ω : Set (Fin n → ℝ)))] (fun x => ramp N N hN (σ * u x)) →
      (fun x => WithLp.ofLp (v.grad x)) =ᵐ[(volume.restrict (Ω : Set (Fin n → ℝ)))]
        (fun x => (σ * N⁻¹) • {x | N < σ * u x ∧ σ * u x < N + N}.indicator G₀ x) →
      Integrable (A (T v)) ((volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
        ∫ x, A (T v) x ∂((volume.restrict (Ω : Set (Fin n → ℝ)))) = (σ * N⁻¹) * (∫ x, E N N σ x
            ∂((volume.restrict (Ω : Set (Fin n → ℝ))))) +
          ∫ x, ramp N N hN (σ * u x) * D x ∂((volume.restrict (Ω : Set (Fin n → ℝ)))))
    (hbP : Tendsto (fun N => N⁻¹ * ∫ x, E N N 1 x ∂((volume.restrict (Ω : Set (Fin n → ℝ))))) atTop
      (𝓝 (∫ x, φ x ∂(μp₀ : Measure ↥(P.carrier Ω)))))
    (hbM : Tendsto (fun N => N⁻¹ * ∫ x, E N N (-1) x ∂((volume.restrict (Ω : Set (Fin n → ℝ)))))
        atTop
      (𝓝 (∫ x, φ x ∂(μm₀ : Measure ↥(P.carrier Ω)))))
    (hR4 : ∀ f, IsLipc f → ∀ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[(volume.restrict (Ω : Set (Fin n → ℝ)))] (fun x => f (u x)
          * φ x) →
      Integrable (A w) ((volume.restrict (Ω : Set (Fin n → ℝ)))) ∧ μd₀.Integrable (fun x => f
          (ut₀ x) * φ x) ∧
        ∫ x, A w x ∂((volume.restrict (Ω : Set (Fin n → ℝ)))) = (∫ᵛ x, f (ut₀ x) * φ x ∂<•μd₀) +
            ℒ w)
    (h : ℝ → ℝ) (hLip : ∃ K, LipschitzWith K h) (hb : ∃ M : ℝ, ∀ s, |h s| ≤ M)
      (hsupp : HasCompactSupport (deriv h)) (hplus hminus : ℝ)
      (hpLim : Tendsto h atTop (𝓝 hplus)) (hmLim : Tendsto h atBot (𝓝 hminus)) :
      (∃ w : ↥(P.testSubmodule Ω p), (w : SobolevSpace Ω p).value =ᵐ[(volume.restrict (Ω : Set
          (Fin n → ℝ)))]
        (fun x => h (u x) * φ x)) ∧
      ∀ w : ↥(P.testSubmodule Ω p), (w : SobolevSpace Ω p).value =ᵐ[(volume.restrict (Ω : Set
          (Fin n → ℝ)))] (fun x => h (u x) * φ x) →
        Integrable (A w) ((volume.restrict (Ω : Set (Fin n → ℝ)))) ∧ μd₀.Integrable (fun x => h
            (ut₀ x) * φ x) ∧
        ∫ x, A w x ∂((volume.restrict (Ω : Set (Fin n → ℝ)))) = (∫ᵛ x, h (ut₀ x) * φ x ∂<•μd₀) +
            ℒ w +
          hplus * (∫ x, φ x ∂(μp₀ : Measure ↥(P.carrier Ω))) -
          hminus * (∫ x, φ x ∂(μm₀ : Measure ↥(P.carrier Ω))) := by
  let m := tailVolume Ω
  let R := signedRamp
  let : IsFiniteMeasure μd₀.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hRv {κ ℓ : ℝ} {hℓ : 0 < ℓ} {σ : ℝ} {v : SobolevSpace Ω p}
      (hv : v.value =ᵐ[m] R κ ℓ hℓ σ ∘ u) :
      (T v : SobolevSpace Ω p).value =ᵐ[m] fun x => R κ ℓ hℓ σ (u x) * φ x := by
    filter_upwards [hTval v, hv] with x hx hvx
    simp only [Function.comp_apply, hx, hvx, mul_comm]
  obtain ⟨L, hL⟩ := hLip
  obtain ⟨Cb, hCb⟩ := hb
  have hCb₀ := (abs_nonneg (h 0)).trans (hCb 0)
  obtain ⟨k, hk₀, hhp, hhm⟩ := constant_tails hL hsupp hpLim hmLim
  refine ⟨hTest h L k hL hk₀
    (fun s hs => (hhp s hs).trans (hhp k le_rfl).symm)
    (fun s hs => (hhm s hs).trans (hhm (-k) le_rfl).symm), ?_⟩
  intro w hw
  let N (j : ℕ) : ℝ := k + 1 + j
  have hn (j : ℕ) : 1 ≤ N j := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hn₀ (j : ℕ) : 0 < N j := zero_lt_one.trans_le (hn j)
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  let rp (j : ℕ) := R (N j) (N j) (hn₀ j) 1
  let rm (j : ℕ) := R (N j) (N j) (hn₀ j) (-1)
  choose vP hvP hgP using fun j => hRampJet (N j) (hn₀ j) 1 (Or.inl rfl)
  choose vM hvM hgM using fun j => hRampJet (N j) (hn₀ j) (-1) (Or.inr rfl)
  let wN (j : ℕ) := w - hplus • T (vP j) - hminus • T (vM j)
  let f (j : ℕ) (s : ℝ) := h s - hplus * rp j s - hminus * rm j s
  have hf (j : ℕ) : IsLipc (f j) :=
    isLipc_cutoff hL (by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) j]) (hn₀ j) hhp hhm
      hRampLipschitz
  have hwN (j : ℕ) : (wN j : SobolevSpace Ω p).value =ᵐ[m] fun x => f j (u x) * φ x := by
    let W := (w : SobolevSpace Ω p).value
    let Pj := (T (vP j) : SobolevSpace Ω p).value
    let Mj := (T (vM j) : SobolevSpace Ω p).value
    filter_upwards [Lp.coeFn_sub W (hplus • Pj), Lp.coeFn_sub (W - hplus • Pj) (hminus • Mj),
      Lp.coeFn_smul hplus Pj, Lp.coeFn_smul hminus Mj, hRv (hvP j), hRv (hvM j), hw] with
      x h₁ h₂ h₃ h₄ hvPx hvMx hwX
    change ((W - hplus • Pj) - hminus • Mj) x = f j (u x) * φ x
    rw [h₂, Pi.sub_apply, h₁, Pi.sub_apply, h₃, h₄, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul]
    change W x = _ at hwX
    change Pj x = rp j (u x) * φ x at hvPx
    change Mj x = rm j (u x) * φ x at hvMx
    rw [hwX, hvPx, hvMx]
    dsimp [f]
    ring
  have hR4N (j : ℕ) := hR4 (f j) (hf j) _ (hwN j)
  have hAP (j : ℕ) := hRint (N j) (hn₀ j) 1 (Or.inl rfl) (hvP j) (hgP j)
  have hAM (j : ℕ) := hRint (N j) (hn₀ j) (-1) (Or.inr rfl) (hvM j) (hgM j)
  have hAl (j : ℕ) : A (wN j) =ᵐ[m] fun x => A w x - hplus * A (T (vP j)) x -
      hminus * A (T (vM j)) x := by
    filter_upwards [hA_sub (w - hplus • T (vP j)) (hminus • T (vM j)),
      hA_sub w (hplus • T (vP j)), hA_smul hplus (T (vP j)), hA_smul hminus (T (vM j))]
      with x h₁ h₂ h₃ h₄
    simpa only [wN, Pi.sub_apply, h₂, h₃, h₄] using h₁
  have hAw : Integrable (A w) m := by
    refine (((hR4N 0).1.add ((hAP 0).1.const_mul hplus)).add
      ((hAM 0).1.const_mul hminus)).congr ?_
    filter_upwards [hAl 0] with x hx
    simp only [Pi.add_apply, hx]
    ring
  have hcalc (j : ℕ) : (∫ x, A w x ∂m) =
      (∫ᵛ x, f j (ut₀ x) * φ x ∂<•μd₀) + ℒ (wN j) +
        hplus * (∫ x, A (T (vP j)) x ∂m) + hminus * (∫ x, A (T (vM j)) x ∂m) := by
    have he := (hR4N j).2.2
    change (∫ x, A (wN j) x ∂m) = _ at he
    rw [integral_congr_ae (hAl j)] at he
    change (∫ x, ((A w - fun y => hplus * A (T (vP j)) y) x -
      hminus * A (T (vM j)) x) ∂m) = _ at he
    rw [integral_sub (hAw.sub ((hAP j).1.const_mul hplus)) ((hAM j).1.const_mul hminus)] at he
    simp only [Pi.sub_apply] at he
    rw [integral_sub hAw ((hAP j).1.const_mul hplus), integral_const_mul, integral_const_mul] at he
    linarith only [he]
  have hpoint (s : ℝ) : ∀ᶠ j in atTop, rp j s = 0 ∧ rm j s = 0 := by
    filter_upwards [(tendsto_atTop.1 hN) |s|] with j hj
    exact ⟨(ramp_spec _ _ (hn₀ j)).1 _ (by simpa using (le_abs_self s).trans hj),
      (ramp_spec _ _ (hn₀ j)).1 _ (by simpa using (neg_le_abs s).trans hj)⟩
  have huf (x : ↥(P.carrier Ω)) :
      Tendsto (fun j => f j (ut₀ x) * φ x) atTop (𝓝 (h (ut₀ x) * φ x)) :=
    tendsto_const_nhds.congr' ((hpoint (ut₀ x)).mono fun j hj => by simp [f, hj.1, hj.2])
  have hfd : AEStronglyMeasurable (fun x : ↥(P.carrier Ω) => h (ut₀ x) * φ x) μd₀.variation :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hR4N j).2.1.1) (Eventually.of_forall huf)
  have hdiff : μd₀.Integrable (fun x => h (ut₀ x) * φ x) :=
    Integrable.of_bound hfd (Cb * Cφ) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCb _) (hφbound x) (abs_nonneg _) hCb₀)
  have hdfLim : Tendsto (fun j => ∫ᵛ x, f j (ut₀ x) * φ x ∂<•μd₀) atTop
      (𝓝 (∫ᵛ x, h (ut₀ x) * φ x ∂<•μd₀)) := by
    refine VectorMeasure.tendsto_integral_of_dominated_convergence
      (fun _ => (Cb + |hplus| + |hminus|) * Cφ)
      (fun j => (hR4N j).2.1.1) (integrable_const _) (fun j => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall huf)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hφbound x) (abs_nonneg _) (by positivity)
    have h₁ (z y : ℝ) : |z - y| ≤ |z| + |y| := by simpa [sub_eq_add_neg] using abs_add_le z (-y)
    have hb' (j : ℕ) (s : ℝ) : |hplus * rp j s| ≤ |hplus| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hRampBound _ _ _ _)
    have hb'' (j : ℕ) (s : ℝ) : |hminus * rm j s| ≤ |hminus| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hRampBound _ _ _ _)
    exact (h₁ _ _).trans (add_le_add ((h₁ _ _).trans (add_le_add (hCb _) (hb' j _))) (hb'' j _))
  have hvPLim := vanishing_ramps hΩb hp₁ (Or.inl rfl) hRampBound humeas hCu hn hN hvP hgP
  have hvMLim := vanishing_ramps hΩb hp₁ (Or.inr rfl) hRampBound humeas hCu hn hN hvM hgM
  have hwLim : Tendsto wN atTop (𝓝 w) := by
    have h₁ := (hT.tendsto 0).comp hvPLim
    have h₂ := (hT.tendsto 0).comp hvMLim
    have hw' : Tendsto (fun _ : ℕ => w) atTop (𝓝 w) := tendsto_const_nhds
    have h := (hw'.sub (h₁.const_smul hplus)).sub (h₂.const_smul hminus)
    simpa only [Function.comp_apply, hTzero, smul_zero, sub_zero] using h
  have hLoadLim := (ℒ.continuous.tendsto w).comp hwLim
  have hDlimP := tendsto_integral_mul_zero hD rp (fun j => hRD _ _ (hn₀ j) 1)
    (fun j s => hRampBound _ _ _ (1 * s)) (fun s => (hpoint s).mono fun _ h => h.1)
  have hDlimM := tendsto_integral_mul_zero hD rm (fun j => hRD _ _ (hn₀ j) (-1))
    (fun j s => hRampBound _ _ _ (-1 * s)) (fun s => (hpoint s).mono fun _ h => h.2)
  have hbandP := hbP.comp hN
  have hbandM := hbM.comp hN
  have hlimP := (hbandP.add hDlimP).congr fun j => by simpa only [Function.comp_apply, rp, R,
      signedRamp, one_mul] using (hAP j).2.symm
  have hlimM := (hbandM.neg.add hDlimM).congr fun j => by
    simpa only [Function.comp_apply, rm, R, signedRamp, neg_mul, one_mul] using (hAM j).2.symm
  have hlim := ((hdfLim.add hLoadLim).add (hlimP.const_mul hplus)).add (hlimM.const_mul hminus)
  have hId := tendsto_nhds_unique tendsto_const_nhds (hlim.congr fun j => (hcalc j).symm)
  exact ⟨hAw, hdiff, by simpa only [add_zero, mul_neg, ← sub_eq_add_neg] using hId⟩

end PLaplace.Paper

end
