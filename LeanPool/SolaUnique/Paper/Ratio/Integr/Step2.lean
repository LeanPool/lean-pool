/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.RatioId
import LeanPool.SolaUnique.Paper.Ratio.Setup.BandEnergy
import LeanPool.SolaUnique.Paper.Ratio.Setup.RatioDerivative
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Integr: Step2 -/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace PLaplace.Paper

private theorem cutoff_between {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) :
    0 ≤ evenCutoffN N hN s ∧ evenCutoffN N hN s ≤ 1 := by
  have h := (ramp_spec N N hN).1 (-s) (by linarith)
  unfold evenCutoffN evenCutoff
  rw [h, sub_zero]
  unfold ramp
  have hn : 0 ≤ min 1 (max (s - N) 0 / N) :=
    le_min zero_le_one (div_nonneg (le_max_right _ _) hN.le)
  exact ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ hn⟩

private theorem cutoff_mono {N M s : ℝ} (hN : 0 < N) (hM : 0 < M) (hNM : N ≤ M)
    (hs : 0 ≤ s) : evenCutoffN N hN s ≤ evenCutoffN M hM s := by
  have hr (k : ℝ) (hk : 0 < k) : evenCutoffN k hk s = 1 - min 1 (max (s / k - 1) 0) := by
    unfold evenCutoffN evenCutoff
    rw [(ramp_spec k k hk).1 (-s) (by linarith), sub_zero]
    unfold ramp
    rw [← max_div_div_right hk.le, sub_div, div_self hk.ne', zero_div]
  rw [hr N hN, hr M hM]
  exact sub_le_sub_left (min_le_min_left _ (max_le_max_right _ (sub_le_sub_right
    (div_le_div_of_nonneg_left hs hN hNM) _))) _

private theorem cutoff_continuous (N : ℝ) (hN : 0 < N) :
    Continuous (evenCutoffN N hN) := by
  unfold evenCutoffN evenCutoff ramp
  fun_prop

private theorem abs_setIntegral_le_of_supported_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s k B : Set X} {f d : X → ℝ} {M : ℝ}
    (hk : MeasurableSet k) (hsub : s ∩ k ⊆ B) (hf : IntegrableOn f s μ)
    (hbound : ∀ᵐ x ∂μ.restrict s, (x ∈ k → |f x| ≤ d x) ∧ (x ∉ k → f x = 0))
    (hM : 0 ≤ M) (hd : ∫⁻ x in B, ENNReal.ofReal (d x) ∂μ ≤ ENNReal.ofReal M) :
    |∫ x in s, f x ∂μ| ≤ M := by
  apply (ENNReal.ofReal_le_ofReal_iff hM).1
  calc
    _ ≤ ENNReal.ofReal (∫ x in s, |f x| ∂μ) :=
      ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
    _ = ∫⁻ x in s, ENNReal.ofReal |f x| ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hf.abs (ae_of_all _ fun _ => abs_nonneg _)
    _ ≤ ∫⁻ x in s, k.indicator (fun x => ENNReal.ofReal (d x)) x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with x hx
      by_cases hxk : x ∈ k
      · rw [indicator_of_mem hxk]
        exact ENNReal.ofReal_le_ofReal (hx.1 hxk)
      · rw [indicator_of_notMem hxk, hx.2 hxk, abs_zero, ENNReal.ofReal_zero]
    _ ≤ _ := by
      rw [lintegral_indicator hk, Measure.restrict_restrict hk, inter_comm]
      exact (lintegral_mono_set hsub).trans hd

private theorem cutoff_limit_integral {n : ℕ} {Q' : TopologicalSpace.Opens (Fin n → ℝ)}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKQ : K ⊆ (Q' : Set (Fin n → ℝ)))
    {S e η : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hηK : ∀ x ∈ K, η x = 1) (hη : ∀ x, 0 ≤ η x)
    (hS : ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)), 0 ≤ S x)
    (he : ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)), 0 ≤ e x)
    (hC : ∀ (N : ℝ) (hN : 1 ≤ N),
      IntegrableOn (fun x => η x * evenCutoffN N (zero_lt_one.trans_le hN) (S x) * e x)
        (Q' : Set (Fin n → ℝ)) ∧
      (∫ x in (Q' : Set (Fin n → ℝ)), η x * evenCutoffN N (zero_lt_one.trans_le hN) (S x) * e x)
          ≤ C) :
    IntegrableOn e K ∧ (∫ x in K, e x) ≤ C := by
  let μ := volume.restrict (Q' : Set (Fin n → ℝ))
  let a (N : Ici (1 : ℝ)) x := η x * evenCutoffN N (zero_lt_one.trans_le N.property) (S x) * e x
  have ha (N : Ici (1 : ℝ)) : Integrable (a N) μ := (hC N N.property).1
  have hpos (N : Ici (1 : ℝ)) : 0 ≤ᵐ[μ] a N := by
    filter_upwards [hS, he] with x hs hx
    exact mul_nonneg (mul_nonneg (hη x) (cutoff_between _ hs).1) hx
  have hlim (x : Fin n → ℝ) : (fun N => a N x) =ᶠ[atTop] fun _ => η x * e x := by
    filter_upwards [eventually_ge_atTop (⟨max 1 |S x|, le_max_left _ _⟩ : Ici (1 : ℝ))]
      with N hN
    have hc := (evenCutoff_spec (N : ℝ) N (zero_lt_one.trans_le N.property)
        (zero_lt_one.trans_le N.property)).2.1
      (S x) ((le_max_right 1 _).trans hN)
    simp only [a, evenCutoffN, hc, mul_one]
  have hC₀ : 0 ≤ C :=
    (integral_nonneg_of_ae (hpos ⟨1, le_rfl⟩)).trans (hC 1 le_rfl).2
  let level (i : ℕ) : Ici (1 : ℝ) := ⟨(i : ℝ) + 1, by
    change 1 ≤ (i : ℝ) + 1
    exact le_add_of_nonneg_left (Nat.cast_nonneg i)⟩
  let F (i : ℕ) x := ENNReal.ofReal (a (level i) x)
  have hmono : ∀ᵐ x ∂μ, Monotone fun i => F i x := by
    filter_upwards [hS, he] with x hs hx i j hij
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (cutoff_mono _ _ (by dsimp [level]; exact_mod_cast Nat.add_le_add_right hij 1) hs) (hη x)) hx
  have hsup : ∀ᵐ x ∂μ, (⨆ i : ℕ, F i x) = ENNReal.ofReal (η x * e x) := by
    filter_upwards [hS, he] with x hs hx
    refine le_antisymm (iSup_le (fun i => ?_)) ?_
    · apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hη x) (cutoff_between _ hs).2) hx
    · obtain ⟨i, hi⟩ := exists_nat_ge |S x|
      have hN : |S x| ≤ (level i : ℝ) := hi.trans (by dsimp [level]; linarith)
      have hc := (evenCutoff_spec (level i : ℝ) (level i : ℝ)
        (zero_lt_one.trans_le (level i).property) (zero_lt_one.trans_le (level i).property)).2.1
            (S x) hN
      exact le_iSup_of_le i (by rw [show F i x = ENNReal.ofReal (η x * e x) by simp [F, a,
          evenCutoffN, hc]])
  have hbound : ∫⁻ x, ENNReal.ofReal (η x * e x) ∂μ ≤ ENNReal.ofReal C := by
    rw [← lintegral_congr_ae hsup, lintegral_iSup'
      (fun i => (ha (level i)).aemeasurable.ennreal_ofReal) hmono]
    refine iSup_le fun i => ?_
    change (∫⁻ x, ENNReal.ofReal (a (level i) x) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (ha (level i)) (hpos (level i))]
    exact ENNReal.ofReal_le_ofReal (hC (level i) (level i).property).2
  have hμ : volume.restrict K ≤ μ := Measure.restrict_mono hKQ le_rfl
  have hme : AEStronglyMeasurable e (volume.restrict K) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N => (ha N).1.mono_measure hμ) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have ht : Tendsto (fun N => a N x) atTop (𝓝 (η x * e x)) :=
      tendsto_const_nhds.congr' (hlim x).symm
    simpa [hηK x hx] using ht
  have heK := ae_mono hμ he
  have hlin : ∫⁻ x in K, ENNReal.ofReal (e x) ≤ ENNReal.ofReal C := by
    have hηe : ∀ᵐ x ∂volume.restrict K, ENNReal.ofReal (e x) = ENNReal.ofReal (η x * e x) := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [hηK x hx, one_mul]
    rw [lintegral_congr_ae hηe]
    exact (lintegral_mono' hμ le_rfl).trans hbound
  have hint : IntegrableOn e K :=
    (lintegral_ofReal_ne_top_iff_integrable hme heK).1 (hlin.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC₀).1 ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint heK]
  exact hlin

private theorem weighted_len_identity {n : ℕ} {p S : ℝ} (hS : 0 < S) (Z : Fin n → ℝ) :
    len Z ^ p / S = S ^ (p - 1) * len (S⁻¹ • Z) ^ p := by
  rw [len_smul_of_nonneg (inv_nonneg.mpr hS.le), Real.mul_rpow (inv_nonneg.mpr hS.le)
      (len_nonneg _),
    ← Real.rpow_neg_eq_inv_rpow, ← mul_assoc, ← Real.rpow_add hS, show p - 1 + -p = -1 by ring,
    Real.rpow_neg_one, div_eq_mul_inv, mul_comm]

private theorem ratio_cutoff_energy {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) {Λ : ℝ} (hΛ : 0 < Λ)
    (b E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 2 ≤ I)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar c : ℝ)
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hId : (∀ (N : ℝ) (hN : 1 ≤ N) (t₀ : unitInterval) (η : (Fin n → ℝ) → ℝ),
        (∃ K : NNReal, LipschitzWith K η) → HasCompactSupport η →
        tsupport η ⊆ (Q' : Set (Fin n → ℝ)) →
          let χ : ℝ → ℝ := evenCutoffN N (zero_lt_one.trans_le hN)
          IntegrableOn
              (fun x => η x * χ (ratioS v₁ v₂ cStar x) * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x)
              (Q' : Set (Fin n → ℝ)) ∧
          IntegrableOn
              (fun x => χ (ratioS v₁ v₂ cStar x) *
                dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (WithLp.ofLp (smoothGradient η x)))
              (Q' : Set (Fin n → ℝ)) ∧
          IntegrableOn
              (fun x => η x *
                dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (ratioXi H₁ x + ratioZeta H₂ x))
              (ratioBand Q' v₁ v₂ cStar N hN) ∧
          (∫ x in (Q' : Set (Fin n → ℝ)),
              η x * χ (ratioS v₁ v₂ cStar x) * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x) +
            (∫ x in (Q' : Set (Fin n → ℝ)), χ (ratioS v₁ v₂ cStar x) *
              dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (WithLp.ofLp (smoothGradient η x))) =
            (1 / N) * ∫ x in ratioBand Q' v₁ v₂ cStar N hN, η x *
              dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x) (ratioXi H₁ x + ratioZeta H₂ x)))
    (hR : ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q' : Set (Fin n → ℝ)) →
      IntegrableOn (fun x => (len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
        len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn) / ratioS v₁ v₂ cStar x) K)
    (hebar : ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)),
      0 ≤ ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x + c *
        ((len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
          len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn) / ratioS v₁ v₂ cStar x))
    (hJ : ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)),
      len (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂
        (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) x) ≤
        Λ * ratioGradSum H₁ H₂ x ^ (p - 1))
    (hS : AEMeasurable (ratioS v₁ v₂ cStar) (volume.restrict (Q' : Set (Fin n → ℝ))))
    (hGp : MemLp (ratioGradSum H₁ H₂) (ENNReal.ofReal (p - 1))
      (volume.restrict (Q' : Set (Fin n → ℝ))))
    (hGint : Integrable (fun x => ratioGradSum H₁ H₂ x ^ (p - 1))
      (volume.restrict (Q' : Set (Fin n → ℝ)))) :
    let S := ratioS v₁ v₂ cStar
    let R := fun x => (len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
      len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn) / S x
    let e := ratioEnergy p hp b v₁ v₂ cStar H₁ H₂
    let ebar := fun x => e x + c * R x
    ∀ (K : Set (Fin n → ℝ)) (hK : IsCompact K) (hKQ : K ⊆ (Q' : Set (Fin n → ℝ)))
      (η : (Fin n → ℝ) → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
      (hηQ : tsupport η ⊆ (Q' : Set (Fin n → ℝ))) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
      (hηK : ∀ x ∈ K, η x = 1),
      ∃ C : ℝ, (∀ (N : ℝ) (hN : 1 ≤ N),
        IntegrableOn (fun x => η x * evenCutoffN N (zero_lt_one.trans_le hN) (S x) * ebar x)
          (Q' : Set (Fin n → ℝ)) ∧
        (∫ x in (Q' : Set (Fin n → ℝ)), η x * evenCutoffN N (zero_lt_one.trans_le hN) (S x) *
          ebar x) ≤ C) ∧ IntegrableOn ebar K ∧ (∫ x in K, ebar x) ≤ C := by
  intro S R e ebar K hK hKQ η hη hηc hηQ hη01 hηK
  let μ := volume.restrict (Q' : Set (Fin n → ℝ))
  let G := ratioGradSum H₁ H₂
  let DS := fun x => ratioXi H₁ x + ratioZeta H₂ x
  let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let J := ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀
  have hs : ∀ᵐ x ∂μ, 2 ≤ S x := hset.ae_bounds.mono fun _ hx => hx.2.2.1
  have hG₀ (x) : 0 ≤ G x := add_nonneg (len_nonneg _) (len_nonneg _)
  let L := tsupport η
  let Dη := fun x => WithLp.ofLp (smoothGradient η x)
  have hL : IsCompact L := hηc
  have hLm := hL.measurableSet
  have hμL : volume.restrict L ≤ μ := Measure.restrict_mono hηQ le_rfl
  have hLip := ContDiff.lipschitzWith_of_hasCompactSupport hηc hη (by simp)
  obtain ⟨B, hB⟩ := (hasCompactSupport_smoothGradient hηc).exists_bound_of_continuous
    (continuous_smoothGradient hη)
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hD (x) : len (Dη x) ≤ B₀ :=
    (norm_ofLp_eq_len (smoothGradient η x)).symm.le.trans ((hB x).trans (le_max_left _ _))
  have hDzero (x) (hx : x ∉ L) : Dη x = 0 := by
    ext i
    simp [Dη, smoothGradient, fderiv_of_notMem_tsupport ℝ hx]
  obtain ⟨C₀, hC₀⟩ := lem_setup.band_energy Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset L hL hηQ
  let C₁ := max C₀ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  let Cgrad := Λ * B₀ * ∫ x in L, G x ^ (p - 1)
  let Ccorr := ∫ x in L, |c| * |R x|
  have hCgrad : 0 ≤ Cgrad := mul_nonneg (by positivity)
    (integral_nonneg fun x => Real.rpow_nonneg (hG₀ x) _)
  have hCcorr : 0 ≤ Ccorr := integral_nonneg fun _ => by positivity
  have hRint : IntegrableOn R L := hR L hL hηQ
  have hRdom : IntegrableOn (fun x => |c| * |R x|) L := hRint.abs.const_mul _
  have hunif (N : ℝ) (hN : 1 ≤ N) :
      IntegrableOn (fun x => η x * evenCutoffN N (zero_lt_one.trans_le hN) (S x) * ebar x)
        (Q' : Set (Fin n → ℝ)) ∧
      (∫ x in (Q' : Set (Fin n → ℝ)), η x * evenCutoffN N (zero_lt_one.trans_le hN) (S x) *
        ebar x) ≤ Λ * C₁ + Cgrad + Ccorr := by
    have hN0 : 0 < N := zero_lt_one.trans_le hN
    let χ := evenCutoffN N hN0
    let band := ratioBand Q' v₁ v₂ cStar N hN
    let i₁ := fun x => η x * χ (S x) * e x
    let i₂ := fun x => χ (S x) * dot (J x) (Dη x)
    let i₃ := fun x => η x * dot (J x) (DS x)
    let corr := fun x => η x * χ (S x) * (c * R x)
    obtain ⟨hi₁, hi₂, hi₃, hi⟩ := hId N hN t₀ η hLip hηc hηQ
    change Integrable i₁ μ at hi₁
    change Integrable i₂ μ at hi₂
    change IntegrableOn i₃ band at hi₃
    change (∫ x, i₁ x ∂μ) + (∫ x, i₂ x ∂μ) = (1 / N) * ∫ x in band, i₃ x at hi
    have hχ : ∀ᵐ x ∂μ, 0 ≤ χ (S x) ∧ χ (S x) ≤ 1 :=
      hs.mono fun _ hx => cutoff_between hN0 (by linarith)
    have hχm := (cutoff_continuous N hN0).measurable.comp_aemeasurable hS
    have hi₂bound : |∫ x, i₂ x ∂μ| ≤ Cgrad := by
      refine abs_setIntegral_le_of_supported_bound (k := L) (B := L)
        (d := fun x => Λ * B₀ * G x ^ (p - 1)) hLm inter_subset_right hi₂ ?_ hCgrad ?_
      · filter_upwards [hJ, hχ] with x hj hx
        refine ⟨fun _ => ?_, fun h => ?_⟩
        · calc
            |i₂ x| = χ (S x) * |dot (J x) (Dη x)| := by
              change |χ (S x) * dot (J x) (Dη x)| = _
              rw [abs_mul, abs_of_nonneg hx.1]
            _ ≤ |dot (J x) (Dη x)| := mul_le_of_le_one_left (abs_nonneg _) hx.2
            _ ≤ len (J x) * len (Dη x) := abs_dot_le _ _
            _ ≤ (Λ * G x ^ (p - 1)) * B₀ :=
              mul_le_mul hj (hD x) (len_nonneg _) (mul_nonneg hΛ.le (Real.rpow_nonneg (hG₀ x) _))
            _ = _ := by ring
        · simp [i₂, hDzero x h, dot]
      · have hd := (hGint.mono_measure hμL).const_mul (Λ * B₀)
        rw [← ofReal_integral_eq_lintegral_ofReal hd
          (ae_of_all _ fun x => mul_nonneg (by positivity) (Real.rpow_nonneg (hG₀ x) _)),
          integral_const_mul]
    have hbandQ : band ⊆ (Q' : Set (Fin n → ℝ)) := fun _ hx => hx.1
    have hμband : volume.restrict band ≤ μ := Measure.restrict_mono hbandQ le_rfl
    have hi₃bound : |∫ x in band, i₃ x| ≤ Λ * (C₁ * N) := by
      refine abs_setIntegral_le_of_supported_bound (k := L) (B := L ∩ {x | S x < 2 * N})
        (d := fun x => Λ * G x ^ p) hLm (fun _ hx => ⟨hx.2, hx.1.2.2⟩) hi₃ ?_ (by positivity) ?_
      · filter_upwards [ae_mono hμband hJ] with x hj
        refine ⟨fun _ => ?_, fun hx => by simp [i₃, image_eq_zero_of_notMem_tsupport hx]⟩
        calc
          |i₃ x| = η x * |dot (J x) (DS x)| := by
            change |η x * dot (J x) (DS x)| = _
            rw [abs_mul, abs_of_nonneg (hη01 x).1]
          _ ≤ |dot (J x) (DS x)| := mul_le_of_le_one_left (abs_nonneg _) (hη01 x).2
          _ ≤ len (J x) * len (DS x) := abs_dot_le _ _
          _ ≤ (Λ * G x ^ (p - 1)) * G x :=
            mul_le_mul hj (len_add_le _ _) (len_nonneg _) (mul_nonneg hΛ.le (Real.rpow_nonneg
                (hG₀ x) _))
          _ = _ := by
            have hgpow : G x ^ (p - 1) * G x = G x ^ p := by
              calc
                _ = G x ^ (p - 1) * G x ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = _ := by
                  rw [← Real.rpow_add_of_nonneg (hG₀ x) (by linarith : 0 ≤ p - 1) zero_le_one]
                  ring_nf
            rw [mul_assoc, hgpow]
      · have hBμ : volume.restrict (L ∩ {x | S x < 2 * N}) ≤ μ :=
          (Measure.restrict_mono inter_subset_left le_rfl).trans hμL
        have hg := ((hGp.aemeasurable.mono_measure hBμ).pow_const p).ennreal_ofReal
        simp_rw [ENNReal.ofReal_mul hΛ.le]
        rw [lintegral_const_mul'' _ hg]
        exact mul_le_mul_right ((hC₀ N hN).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le))) _
    have hcorr_point : ∀ᵐ x ∂volume.restrict L, |corr x| ≤ |c| * |R x| := by
      filter_upwards [ae_mono hμL hχ] with x hx
      have hηχ : η x * χ (S x) ≤ 1 :=
        (mul_le_of_le_one_left hx.1 (hη01 x).2).trans hx.2
      change |η x * χ (S x) * (c * R x)| ≤ _
      rw [abs_mul, abs_mul (a := c), abs_of_nonneg (mul_nonneg (hη01 x).1 hx.1)]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hηχ
    have hcorr_L : IntegrableOn corr L := by
      refine hRdom.mono' ?_ (by simpa only [Real.norm_eq_abs] using hcorr_point)
      exact ((hη.continuous.aemeasurable.mul (hχm.mono_measure hμL)).mul
        (aemeasurable_const.mul hRint.aemeasurable)).aestronglyMeasurable
    have hcorr_zero (x) (hx : x ∉ L) : corr x = 0 := by
      simp [corr, image_eq_zero_of_notMem_tsupport hx]
    have hcorr : Integrable corr μ :=
      hcorr_L.of_forall_sdiff_eq_zero Q'.isOpen.measurableSet (fun x hx => hcorr_zero x hx.2)
    have hcorr_bound : (∫ x, corr x ∂μ) ≤ Ccorr := by
      change (∫ x in (Q' : Set (Fin n → ℝ)), corr x) ≤ _
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q'.isOpen.measurableSet hηQ
        (fun x hx => hcorr_zero x hx.2)]
      exact integral_mono_ae hcorr_L hRdom (hcorr_point.mono fun x hx => (le_abs_self _).trans hx)
    have hcut_eq : (fun x => η x * χ (S x) * ebar x) = fun x => i₁ x + corr x := by
      funext x
      simp only [ebar, i₁, corr, mul_add]
    rw [show (fun x => η x * evenCutoffN N (zero_lt_one.trans_le hN) (S x) * ebar x) =
      (fun x => i₁ x + corr x) from hcut_eq]
    refine ⟨hi₁.add hcorr, ?_⟩
    change (∫ x, i₁ x + corr x ∂μ) ≤ _
    rw [integral_add hi₁ hcorr]
    have hb₃ : (1 / N) * ∫ x in band, i₃ x ≤ Λ * C₁ := by
      calc
        _ ≤ (1 / N) * (Λ * (C₁ * N)) := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans hi₃bound) (by positivity)
        _ = _ := by field_simp
    linarith [neg_le_abs (∫ x, i₂ x ∂μ)]
  have hpass := cutoff_limit_integral hK hKQ hηK (fun x => (hη01 x).1)
    (hs.mono fun _ hx => by linarith) hebar hunif
  exact ⟨_, hunif, hpass⟩

/-- `lem:integr#step2`: the corrected energy is nonnegative, the cutoff
integrals are uniformly bounded, and the energy and weak gradient have the stated local
integrability. -/
theorem lem_integr.step2 (p : ℝ) (hp : 2 < p) (ν : ℝ) (hν : 0 < ν) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∃ c : ℝ, ∀ {n : ℕ} (hpn : p < n) (Q : TopologicalSpace.Opens (Fin n → ℝ)) (Λ : ℝ)
      (hνΛ : ν < Λ) (b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 2 ≤ I)
      (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
      (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
      (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ),
      IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar →
      SatisfiesCenteredStructure Q p hp hpn ν Λ b →
      SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A →
      IsRecessionDecomposition Q p hp hpn b A E →
      ∀ m : Radon.LocalSigned Q, IsLocalFluxLimitMeasure Q mSeq m →
      (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) →
      let S := ratioS v₁ v₂ cStar
      let P := fun x => len (ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p / S x
      let R := fun x => (len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
        len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn) / S x
      let e := ratioEnergy p hp b v₁ v₂ cStar H₁ H₂
      let ebar := fun x => e x + c * R x
      (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q' : Set (Fin n → ℝ)) → IntegrableOn R K) →
      (∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)), 0 ≤ (ν / 2) * P x ∧ (ν / 2) * P x ≤ ebar x) ∧
      (∀ (K : Set (Fin n → ℝ)), IsCompact K → K ⊆ (Q' : Set (Fin n → ℝ)) →
        ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
          tsupport η ⊆ (Q' : Set (Fin n → ℝ)) →
          (∀ x, 0 ≤ η x ∧ η x ≤ 1) → (∀ x ∈ K, η x = 1) →
          ∃ C : ℝ, (∀ (N : ℝ) (hN : 1 ≤ N),
            IntegrableOn (fun x => η x * evenCutoffN N (zero_lt_one.trans_le hN) (S x) * ebar x)
              (Q' : Set (Fin n → ℝ)) ∧
            (∫ x in (Q' : Set (Fin n → ℝ)), η x * evenCutoffN N (zero_lt_one.trans_le hN) (S x) *
              ebar x) ≤ C) ∧ IntegrableOn ebar K ∧ (∫ x in K, ebar x) ≤ C) ∧
      (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q' : Set (Fin n → ℝ)) →
        IntegrableOn e K ∧ IntegrableOn P K) ∧
      (∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)), P x =
        S x ^ (p - 1) * len ((S x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p) ∧
      MemSobolevLoc Q' p (by linarith) (ratioT v₁ v₂ cStar)
        (fun x => (S x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x) := by
  dsimp only
  obtain ⟨c, hidentity⟩ := lem_ratio_id p hp ν hν
  refine ⟨c, ?_⟩
  intro n hpn Q Λ hνΛ b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset hb hA hAE m hm hpolar hR
  obtain ⟨hId, hlower⟩ :=
    hidentity hpn Q Λ hνΛ b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
      hset hb hA hAE m hm hpolar
  let μ := volume.restrict (Q' : Set (Fin n → ℝ))
  let S := ratioS v₁ v₂ cStar
  let Z := ratioZ v₁ v₂ cStar H₁ H₂
  let G := ratioGradSum H₁ H₂
  let DS := fun x => ratioXi H₁ x + ratioZeta H₂ x
  let Dt := fun x => (S x)⁻¹ • Z x
  let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let J := ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀
  let R := fun x => (len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
    len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn) / S x
  let e := ratioEnergy p hp b v₁ v₂ cStar H₁ H₂
  let P := fun x => len (Z x) ^ p / S x
  let ebar := fun x => e x + c * R x
  have hΛ : 0 < Λ := hν.trans hνΛ
  have hs : ∀ᵐ x ∂μ, 2 ≤ S x := hset.ae_bounds.mono fun _ hx => hx.2.2.1
  have hG₀ (x) : 0 ≤ G x := add_nonneg (len_nonneg _) (len_nonneg _)
  have hebar : ∀ᵐ x ∂μ, 0 ≤ (ν / 2) * P x ∧ (ν / 2) * P x ≤ ebar x := by
    filter_upwards [hs, hlower] with x hx hl
    have hS0 : 0 < S x := by linarith
    refine ⟨mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg (len_nonneg _) _) hS0.le), ?_⟩
    have he := hl.1
    change ν * len (Z x) ^ p / (2 * S x) -
      c / S x * (len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
        len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn) ≤ e x at he
    have hfirst : ν * len (Z x) ^ p / (2 * S x) = (ν / 2) * P x := by dsimp [P]; ring
    have hsecond : c / S x * (len (E x (ratioXi H₁ x)) ^ conjExponent n p hp hpn +
        len (E x (ratioZeta H₂ x)) ^ conjExponent n p hp hpn) = c * R x := by dsimp [R]; ring
    rw [hfirst, hsecond] at he
    exact sub_le_iff_le_add.mp he
  have hJ : ∀ᵐ x ∂μ, len (J x) ≤ Λ * G x ^ (p - 1) :=
    hlower.mono fun x hx => (hx.2 t₀).1.trans (hx.2 t₀).2
  obtain ⟨hu, hv⟩ := hset.gradients (p - 1) (by linarith) (sStar_spec n p hp hpn).1
  have hμQ : μ ≤ volume.restrict (closure (Q' : Set (Fin n → ℝ))) :=
    Measure.restrict_mono subset_closure le_rfl
  have hU := (memLp_of_isCompact hu.1 hset.compact_closure hset.closure_subset).mono_measure hμQ
  have hV := (memLp_of_isCompact hv.1 hset.compact_closure hset.closure_subset).mono_measure hμQ
  have hξ := (memLp_of_isCompact hu.2.1 hset.compact_closure hset.closure_subset).mono_measure hμQ
  have hζ := (memLp_of_isCompact hv.2.1 hset.compact_closure hset.closure_subset).mono_measure hμQ
  have hS : AEMeasurable S μ := hU.aemeasurable.add hV.aemeasurable
  have hGp : MemLp G (ENNReal.ofReal (p - 1)) μ := (memLp_len hξ).add (memLp_len hζ)
  have hGint : Integrable (fun x => G x ^ (p - 1)) μ := by
    have ht := hGp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p - 1), Real.norm_of_nonneg (hG₀ _)]
        using ht
  have hCut := ratio_cutoff_energy p hp hpn Q hΛ b E I hI mSeq vSeq v₁ v₂ H₁ H₂
    Q' u₁ u₂ cStar c hset hId hR (hebar.mono fun _ hx => hx.1.trans hx.2)
    hJ hS hGp hGint
  have hratio := lem_setup.ratio_derivative Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset (p - 1) (by linarith) (sStar_spec n p hp hpn).1
  have hweighted : ∀ᵐ x ∂μ, P x = S x ^ (p - 1) * len (Dt x) ^ p :=
    hs.mono fun x hx => weighted_len_identity (by linarith) (Z x)
  have hloc (K : Set (Fin n → ℝ)) (hK : IsCompact K) (hKQ : K ⊆ (Q' : Set (Fin n → ℝ))) :
      IntegrableOn e K ∧ IntegrableOn P K := by
    obtain ⟨η, hη, hηc, hηQ, hη01, U, -, hKU, -, hηU⟩ :=
      exists_smooth_cutoff_eq_one Q'.isOpen hK hKQ
    obtain ⟨_, _, hbar, _⟩ := hCut K hK hKQ η hη hηc hηQ hη01 (fun x hx => hηU x (hKU hx))
    have hμK : volume.restrict K ≤ μ := Measure.restrict_mono hKQ le_rfl
    refine ⟨?_, ?_⟩
    · convert hbar.sub ((hR K hK hKQ).const_mul c) using 1
      funext x
      change e x = e x + c * R x - c * R x
      ring
    · have hDt := (memLp_of_isCompact hratio.2.1 hK hKQ).aestronglyMeasurable
      have hPmeas : AEStronglyMeasurable P (volume.restrict K) := by
        have heq : P =ᵐ[volume.restrict K] (fun x => S x ^ (p - 1) * len (Dt x) ^ p) :=
          ae_mono hμK hweighted
        refine AEStronglyMeasurable.congr ?_ heq.symm
        exact (((hS.mono_measure hμK).pow_const (p - 1)).mul
          ((continuous_len.comp_aestronglyMeasurable hDt).aemeasurable.pow_const
              p)).aestronglyMeasurable
      refine (hbar.const_mul (ν / 2)⁻¹).mono' hPmeas ?_
      filter_upwards [ae_mono hμK hebar] with x hx
      have hν₂ : 0 < ν / 2 := by positivity
      have hPx : 0 ≤ P x := nonneg_of_mul_nonneg_right hx.1 hν₂
      rw [Real.norm_of_nonneg hPx, ← div_eq_inv_mul]
      exact (le_div_iff₀ hν₂).2 (by simpa only [mul_comm] using hx.2)
  have hgrad : ∀ᵐ x ∂μ, len (Dt x) ^ p ≤ (2 : ℝ) ^ (1 - p) * P x := by
    filter_upwards [hs, hweighted] with x hx hw
    have htwo : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hscale : (2 : ℝ) ^ (p - 1) ≤ S x ^ (p - 1) :=
      Real.rpow_le_rpow (by norm_num) hx (by linarith)
    calc
      _ = ((2 : ℝ) ^ (p - 1))⁻¹ * ((2 : ℝ) ^ (p - 1) * len (Dt x) ^ p) := by
        rw [← mul_assoc, inv_mul_cancel₀ htwo.ne', one_mul]
      _ ≤ ((2 : ℝ) ^ (p - 1))⁻¹ * (S x ^ (p - 1) * len (Dt x) ^ p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg
            (len_nonneg _) _))
          (inv_nonneg.mpr htwo.le)
      _ = _ := by rw [← hw, ← Real.rpow_neg (by norm_num), neg_sub]
  refine ⟨hebar, hCut, hloc, hweighted, ?_⟩
  refine ⟨?_, ?_, hratio.2.2⟩
  · intro V hV hVQ
    have hVK : (V : Set (Fin n → ℝ)) ⊆ Q' := subset_closure.trans hVQ
    have hμV : volume.restrict (V : Set (Fin n → ℝ)) ≤ μ := Measure.restrict_mono hVK le_rfl
    have hi : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hV.measure_lt_top).ne
    refine MemLp.of_bound (hratio.1 V hV hVQ).aestronglyMeasurable 1 ?_
    filter_upwards [ae_mono hμV hset.ae_bounds] with x hx
    rw [Real.norm_of_nonneg hx.2.2.2.1.le]
    exact hx.2.2.2.2.le
  · intro V hV hVQ
    have hVK : (V : Set (Fin n → ℝ)) ⊆ Q' := subset_closure.trans hVQ
    have hμV : volume.restrict (V : Set (Fin n → ℝ)) ≤ μ := Measure.restrict_mono hVK le_rfl
    have hDt := (hratio.2.1 V hV hVQ).aestronglyMeasurable
    apply (integrable_norm_rpow_iff hDt (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
    refine (((hloc _ hV hVQ).2.mono_set subset_closure).const_mul ((2 : ℝ) ^ (1 - p))).mono'
      (hDt.norm.aemeasurable.pow_const p).aestronglyMeasurable ?_
    filter_upwards [ae_mono hμV hgrad] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_le_len _) (by linarith)).trans hx

end PLaplace.Paper

end
