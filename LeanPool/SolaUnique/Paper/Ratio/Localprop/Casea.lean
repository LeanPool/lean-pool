/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop

import LeanPool.SolaUnique.Paper.Ratio.Setup.BandEnergy
import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Localprop: Casea -/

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

private theorem band_holder {X : Type*} [MeasurableSpace X] {r s : ℝ}
    (hrs : r.HolderConjugate s) (μ : Ici (1 : ℝ) → Measure X) (f g : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : ∀ N, AEStronglyMeasurable f (μ N)) (hgm : ∀ N, AEStronglyMeasurable g (μ N))
    (hf : ∀ N, (∫⁻ x, ENNReal.ofReal (f x ^ r) ∂μ N) < ⊤)
    (hg : ∀ N, (∫⁻ x, ENNReal.ofReal (g x ^ s) ∂μ N) < ⊤)
    (hsmall : Tendsto (fun N : Ici (1 : ℝ) =>
      ENNReal.ofReal (1 / (N : ℝ)) * ∫⁻ x, ENNReal.ofReal (f x ^ r) ∂μ N) atTop (𝓝 0))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ N : Ici (1 : ℝ), ENNReal.ofReal (1 / (N : ℝ)) *
      ∫⁻ x, ENNReal.ofReal (g x ^ s) ∂μ N ≤ ENNReal.ofReal C) :
    (∀ N, Integrable (fun x => f x * g x) (μ N)) ∧
      Tendsto (fun N : Ici (1 : ℝ) => (1 / (N : ℝ)) * ∫ x, f x * g x ∂μ N) atTop (𝓝 0) := by
  have := hrs.ennrealOfReal
  have hfi (N) : Integrable (fun x => f x ^ r) (μ N) :=
    ⟨((hfm N).aemeasurable.pow_const r).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => Real.rpow_nonneg (hf0 x) r)).2 (hf N)⟩
  have hgi (N) : Integrable (fun x => g x ^ s) (μ N) :=
    ⟨((hgm N).aemeasurable.pow_const s).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => Real.rpow_nonneg (hg0 x) s)).2 (hg N)⟩
  have hfp (N) : MemLp f (ENNReal.ofReal r) (μ N) := by
    refine (integrable_norm_rpow_iff (hfm N) (ENNReal.ofReal_pos.2 hrs.pos).ne'
      ENNReal.ofReal_ne_top).1 ?_
    simpa only [ENNReal.toReal_ofReal hrs.nonneg, Real.norm_of_nonneg (hf0 _)] using hfi N
  have hgp (N) : MemLp g (ENNReal.ofReal s) (μ N) := by
    refine (integrable_norm_rpow_iff (hgm N) (ENNReal.ofReal_pos.2 hrs.symm.pos).ne'
      ENNReal.ofReal_ne_top).1 ?_
    simpa only [ENNReal.toReal_ofReal hrs.symm.nonneg, Real.norm_of_nonneg (hg0 _)] using hgi N
  refine ⟨fun N => (hfp N).integrable_mul (hgp N), ?_⟩
  have hi0 (N : Ici (1 : ℝ)) : 0 ≤ 1 / (N : ℝ) := one_div_nonneg.mpr (zero_le_one.trans N.2)
  have hF0 (N) : 0 ≤ ∫ x, f x ^ r ∂μ N := integral_nonneg fun x => Real.rpow_nonneg (hf0 x) r
  have hG0 (N) : 0 ≤ ∫ x, g x ^ s ∂μ N := integral_nonneg fun x => Real.rpow_nonneg (hg0 x) s
  have hfSmall : Tendsto (fun N : Ici (1 : ℝ) => (1 / (N : ℝ)) * ∫ x, f x ^ r ∂μ N) atTop (𝓝 0)
      := by
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hsmall
    simp_rw [Function.comp_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hi0 _),
      ← ofReal_integral_eq_lintegral_ofReal (hfi _) (ae_of_all _ fun x => Real.rpow_nonneg (hf0
          x) r),
      ENNReal.toReal_ofReal (hF0 _), ENNReal.toReal_zero] at ht
    exact ht
  have hgBound (N : Ici (1 : ℝ)) : (1 / (N : ℝ)) * ∫ x, g x ^ s ∂μ N ≤ C := by
    have h := hbound N
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi N) (ae_of_all _ fun x => Real.rpow_nonneg
        (hg0 x) s),
      ← ENNReal.ofReal_mul (hi0 N)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hC).1 h
  have hcomp (N : Ici (1 : ℝ)) :
      (1 / (N : ℝ)) * ∫ x, f x * g x ∂μ N ≤
        (((1 / (N : ℝ)) * ∫ x, f x ^ r ∂μ N) ^ (1 / r)) * C ^ (1 / s) := by
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hrs (ae_of_all _ hf0) (ae_of_all _ hg0)
      ((hfp N).smul_measure (c := ENNReal.ofReal (1 / (N : ℝ))) ENNReal.ofReal_ne_top)
      ((hgp N).smul_measure (c := ENNReal.ofReal (1 / (N : ℝ))) ENNReal.ofReal_ne_top)
    simp only [integral_smul_measure, ENNReal.toReal_ofReal (hi0 N), smul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg (hi0 N) (hG0 N)) (hgBound N) (one_div_nonneg.mpr
          hrs.symm.nonneg))
      (Real.rpow_nonneg (mul_nonneg (hi0 N) (hF0 N)) _))
  have hfPow := hfSmall.rpow_const (Or.inr (one_div_nonneg.mpr hrs.nonneg))
  rw [Real.zero_rpow (one_div_pos.mpr hrs.pos).ne'] at hfPow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using hfPow.mul_const (C ^ (1 / s)))
    (fun N => mul_nonneg (hi0 N) (integral_nonneg fun x => mul_nonneg (hf0 x) (hg0 x))) hcomp

private theorem band_flux_dot_bound {n : ℕ} {p Λ G L e₁ e₂ : ℝ}
    (hp : 2 < p) (hnG : 0 ≤ G) {F H : Fin n → ℝ}
    (hf : len F ≤ Λ * G ^ (p - 2) * L + e₁ + e₂)
    (htri : len H ≤ G) :
    |dot F H| ≤ Λ * (L * G ^ (p - 1)) + e₁ * G + e₂ * G := by
  refine (abs_dot_le _ _).trans ?_
  calc
    _ ≤ (Λ * G ^ (p - 2) * L + e₁ + e₂) * G :=
      mul_le_mul hf htri (len_nonneg _) ((len_nonneg _).trans hf)
    _ = _ := by
      have hg : G ^ (p - 2) * G = G ^ (p - 1) := by
        calc
          G ^ (p - 2) * G = G ^ (p - 2) * G ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := (Real.rpow_of_add_eq hnG (by linarith)
            (show p - 2 + 1 = p - 1 by ring)).symm
      rw [add_mul, add_mul, show Λ * G ^ (p - 2) * L * G =
        Λ * (L * (G ^ (p - 2) * G)) by ring, hg]

private theorem casea_band_error {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (mSeq : Fin 2 → ℕ → Radon.LocalSigned Q) (vSeq : Fin 2 → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ)
    (hset : IsRatioSetting Q p hp hpn b 2 (by omega) mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (m : Radon.LocalSigned Q) (hm : IsLocalFluxLimitMeasure Q mSeq m) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    (∃ P : Set Q, MeasurableSet P ∧ IsPolar p (Subtype.val '' P) ∧ m.pos Pᶜ = 0 ∧ m.neg Pᶜ = 0) →
    ∀ (k : ℝ) (hk : 0 < k) (η : (Fin n → ℝ) → ℝ), (∃ C : ℝ≥0, LipschitzWith C η) →
      HasCompactSupport η → tsupport η ⊆ Q' →
      let w := fun x => v₁ x - v₂ x
      let F := fun x => b x (H₁ x) - b x (H₂ x)
      let band := fun (N : Ici (1 : ℝ)) => ratioBand Q' v₁ v₂ cStar N N.2
      let err := fun x => η x * trunc k hk (w x) * dot (F x) (H₁ x + H₂ x)
      (∀ N, IntegrableOn err (band N)) ∧
      Tendsto (fun N : Ici (1 : ℝ) => (1 / (N : ℝ)) * ∫ x in band N, err x) atTop (𝓝 0) := by
  classical
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro hpolar k hk η hη hηc hηQ w F band err
  let K := tsupport η
  let μ := volume.restrict (Q' : Set (Fin n → ℝ))
  let μN := fun (N : Ici (1 : ℝ)) => volume.restrict (K ∩ band N)
  let S := ratioS v₁ v₂ cStar
  let G := ratioGradSum H₁ H₂
  let L := fun x => len (H₁ x - H₂ x)
  let e₁ := fun x => len (E x (H₁ x))
  let e₂ := fun x => len (E x (H₂ x))
  let q := conjExponent n p hp hpn
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  have hqp : (p - 1) * q = p := by dsimp [q, conjExponent]; field_simp [show p - 1 ≠ 0 by linarith]
  have hsub : (Q' : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hset.closure_subset
  have hμ : μ ≤ volume.restrict (Q : Set (Fin n → ℝ)) := Measure.restrict_mono hsub le_rfl
  have hband (N) : band N ⊆ (Q' : Set (Fin n → ℝ)) := fun _ hx => hx.1
  have hμN N : μN N ≤ μ := Measure.restrict_mono (inter_subset_right.trans (hband N)) le_rfl
  have hnG (x) : 0 ≤ G x := add_nonneg (len_nonneg _) (len_nonneg _)
  have hL_le (x) : L x ≤ G x := by
    simpa only [L, G, ratioGradSum, ratioXi, ratioZeta, sub_zero, zero_sub, len_neg] using
      len_sub_le (H₁ x) 0 (H₂ x)
  obtain ⟨ν, Λ, hν, hνΛ, hb, ω, heq, hA, hE, hAhom, hbdd, hant, hnon, hr, hI⟩ := hAE
  have hAE : IsRecessionDecomposition Q p hp hpn b A E :=
    ⟨ν, Λ, hν, hνΛ, hb, ω, heq, hA, hE, hAhom, hbdd, hant, hnon, hr, hI⟩
  have hΛ : 0 ≤ Λ := zero_le_one.trans hb.2.2.2.1
  have hi₁ := (hset.limit₁.choose_spec.2.1 1 le_rfl (by linarith [(sStar_spec n p hp hpn).1])).1
  have hi₂ := (hset.limit₂.choose_spec.2.1 1 le_rfl (by linarith [(sStar_spec n p hp hpn).1])).1
  have hv₁ := ((locallyIntegrableOn_of_memLpLoc hi₁.1).aestronglyMeasurable).mono_measure hμ
  have hv₂ := ((locallyIntegrableOn_of_memLpLoc hi₂.1).aestronglyMeasurable).mono_measure hμ
  have hH₁ := (locallyIntegrableOn_of_memLpLoc hi₁.2.1).aestronglyMeasurable
  have hH₂ := (locallyIntegrableOn_of_memLpLoc hi₂.2.1).aestronglyMeasurable
  have hFm : AEStronglyMeasurable F μ :=
    ((aestronglyMeasurable_caratheodory_comp hb.1 hH₁).sub
      (aestronglyMeasurable_caratheodory_comp hb.1 hH₂)).mono_measure hμ
  have hGm : AEStronglyMeasurable G μ :=
    ((continuous_len.comp_aestronglyMeasurable hH₁).add
      (continuous_len.comp_aestronglyMeasurable hH₂)).mono_measure hμ
  have hLm : AEStronglyMeasurable L μ :=
    (continuous_len.comp_aestronglyMeasurable (hH₁.sub hH₂)).mono_measure hμ
  have he₁m : AEStronglyMeasurable e₁ μ :=
    (continuous_len.comp_aestronglyMeasurable (aestronglyMeasurable_caratheodory_comp hE
        hH₁)).mono_measure hμ
  have he₂m : AEStronglyMeasurable e₂ μ :=
    (continuous_len.comp_aestronglyMeasurable (aestronglyMeasurable_caratheodory_comp hE
        hH₂)).mono_measure hμ
  obtain ⟨C, hC⟩ := lem_setup.band_energy Q p hp hpn b 2 (by omega) mSeq vSeq
    v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset K hηc hηQ
  have hGfin (N : Ici (1 : ℝ)) : ∫⁻ x, ENNReal.ofReal (G x ^ p) ∂μN N ≤ ENNReal.ofReal (|C| * (N
      : ℝ)) := by
    refine (lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl).trans
      ((hC N N.2).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _)
          (zero_le_one.trans N.2))))
    exact fun x hx => ⟨hx.1, hx.2.2.2⟩
  have hGunif (N : Ici (1 : ℝ)) :
      ENNReal.ofReal (1 / (N : ℝ)) * ∫⁻ x, ENNReal.ofReal (G x ^ p) ∂μN N ≤ ENNReal.ofReal |C| := by
    have hN : 0 < (N : ℝ) := zero_lt_one.trans_le N.2
    refine (mul_le_mul_right (hGfin N) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hN.le)]
    congr 1
    field_simp
  have hLsmall : Tendsto (fun N : Ici (1 : ℝ) => ENNReal.ofReal (1 / (N : ℝ)) *
      ∫⁻ x, ENNReal.ofReal (L x ^ p) ∂μN N) atTop (𝓝 0) :=
    (ratiop Q p hp hpn b A E 2 (by omega) mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
      hset hAE m hm hpolar).2 K hηc hηQ
  have hEsmall := (lem_integr Q p hp hpn b A E 2 (by omega) mSeq vSeq
    v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset hAE m hm hpolar)
  let ee := fun x => e₁ x ^ q + e₂ x ^ q
  have he0 (x) : 0 ≤ ee x := add_nonneg (Real.rpow_nonneg (len_nonneg _) _) (Real.rpow_nonneg
      (len_nonneg _) _)
  have hS (N : Ici (1 : ℝ)) : ∀ᵐ x ∂μN N, 0 < S x ∧ S x < 2 * N := by
    have hsm : AEStronglyMeasurable S μ := by
      exact ((hv₁.add (aestronglyMeasurable_const (b := cStar))).add
        (hv₂.add (aestronglyMeasurable_const (b := cStar))))
    have hbm : NullMeasurableSet (band N) μ := Q'.isOpen.measurableSet.nullMeasurableSet.inter
      ((nullMeasurableSet_lt aemeasurable_const hsm.aemeasurable).inter
        (nullMeasurableSet_lt hsm.aemeasurable aemeasurable_const))
    have hmem : ∀ᵐ x ∂μN N, x ∈ band N := by
      have hh : μN N ≤ μ.restrict (band N) := by
        rw [Measure.restrict_restrict_of_subset (hband N)]
        exact Measure.restrict_mono inter_subset_right le_rfl
      exact ae_mono hh (ae_restrict_mem₀ hbm)
    filter_upwards [ae_mono (hμN N) hset.ae_bounds, hmem] with x hx hx'
    exact ⟨by linarith [hx.2.2.1], hx'.2.2⟩
  have hEF (N : Ici (1 : ℝ)) :
      ∫⁻ x, ENNReal.ofReal (ee x) ∂μN N < ⊤ := by
    have hiK : Integrable (fun x => ee x / S x) (volume.restrict K) :=
      integrableOn_of_isCompact hEsmall.1 hηc hηQ
    have hi : Integrable (fun x => ee x / S x) (μN N) :=
      hiK.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hcp : ∀ᵐ x ∂μN N, ee x ≤ (2 * (N : ℝ)) * (ee x / S x) := by
      filter_upwards [hS N] with x hx
      rw [← mul_div_assoc, le_div_iff₀ hx.1]
      rw [mul_comm (ee x) (S x)]
      exact mul_le_mul_of_nonneg_right hx.2.le (he0 x)
    have hInt : Integrable (fun x => ee x) (μN N) := by
      refine (hi.const_mul (2 * (N : ℝ))).mono'
        (((he₁m.aemeasurable.pow_const q).add (he₂m.aemeasurable.pow_const
            q)).aestronglyMeasurable.mono_measure
          (hμN N)) (hcp.mono fun x hx => by rwa [Real.norm_of_nonneg (he0 x)])
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ he0)).1 hInt.2
  have hE_le (x) : e₁ x ^ q ≤ ee x ∧ e₂ x ^ q ≤ ee x :=
    ⟨le_add_of_nonneg_right (Real.rpow_nonneg (len_nonneg _) _),
      le_add_of_nonneg_left (Real.rpow_nonneg (len_nonneg _) _)⟩
  have hEs (e : (Fin n → ℝ) → ℝ) (hle : ∀ x, e x ^ q ≤ ee x) :
      Tendsto (fun N : Ici (1 : ℝ) => ENNReal.ofReal (1 / (N : ℝ)) *
        ∫⁻ x, ENNReal.ofReal (e x ^ q) ∂μN N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hEsmall.2.2.2.2.2 K hηc hηQ) (fun _ => bot_le) (fun N => ?_)
    refine mul_le_mul_right (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) _
    exact (hle x).trans (by
      dsimp [ee, ratioXi, ratioZeta]
      linarith [Real.rpow_nonneg (len_nonneg (ratioZ v₁ v₂ cStar H₁ H₂ x)) p])
  let Gp := fun x => G x ^ (p - 1)
  have hGp (x) : Gp x ^ q = G x ^ p := by dsimp [Gp]; rw [← Real.rpow_mul (hnG _), hqp]
  obtain ⟨hI₀, hL₀⟩ := band_holder hpq μN L Gp (fun _ => len_nonneg _) (fun x =>
      Real.rpow_nonneg (hnG x) _)
    (fun N => hLm.mono_measure (hμN N))
    (fun N => (hGm.aemeasurable.pow_const _).aestronglyMeasurable.mono_measure (hμN N))
    (fun N => (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (len_nonneg _) (hL_le x) hpq.nonneg))).trans_lt
      ((hGfin N).trans_lt ENNReal.ofReal_lt_top))
    (fun N => by simp only [hGp]; exact (hGfin N).trans_lt ENNReal.ofReal_lt_top)
    hLsmall |C| (abs_nonneg _) (fun N => by simp only [hGp]; exact hGunif N)
  have smallE (e : (Fin n → ℝ) → ℝ) (h0 : ∀ x, 0 ≤ e x) (hm : AEStronglyMeasurable e μ)
      (hle : ∀ x, e x ^ q ≤ ee x) :=
    band_holder hpq.symm μN e G h0 hnG (fun N => hm.mono_measure (hμN N))
      (fun N => hGm.mono_measure (hμN N))
      (fun N => (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x)).trans_lt (hEF N))
      (fun N => (hGfin N).trans_lt ENNReal.ofReal_lt_top)
      (hEs e hle) |C| (abs_nonneg _) hGunif
  obtain ⟨hI₁, hL₁⟩ := smallE e₁ (fun _ => len_nonneg _) he₁m (fun x => (hE_le x).1)
  obtain ⟨hI₂, hL₂⟩ := smallE e₂ (fun _ => len_nonneg _) he₂m (fun x => (hE_le x).2)
  obtain ⟨Cη, hCη⟩ := hη.choose_spec.continuous.norm.bddAbove_range_of_hasCompactSupport hηc.norm
  let Aη := |Cη| * k
  let dom := fun x => Aη * (Λ * (L x * Gp x) + e₁ x * G x + e₂ x * G x)
  have hDomi (N) : Integrable dom (μN N) :=
    ((((hI₀ N).const_mul Λ).add (hI₁ N)).add (hI₂ N)).const_mul Aη
  have hDom : ∀ᵐ x ∂μ, |err x| ≤ dom x := by
    filter_upwards [ae_mono hμ hAhom, ae_restrict_mem Q'.isOpen.measurableSet] with x hx hx'
    have htri := len_add_le (H₁ x) (H₂ x)
    have hf : len (F x) ≤ Λ * G x ^ (p - 2) * L x + e₁ x + e₂ x := by
      have he :
          F x = (A x (H₁ x) - A x (H₂ x)) + E x (H₁ x) + (-E x (H₂ x)) := by
        simp only [F, heq x (hsub hx')]
        abel
      rw [he]
      exact (len_add_le _ _).trans (add_le_add
        ((len_add_le _ _).trans (add_le_add ((hx 0 (H₁ x) (H₂ x) 0 le_rfl).2.2) le_rfl))
        (by rw [len_neg]))
    have hprod := band_flux_dot_bound hp (hnG x) hf htri
    have hηx : |η x| ≤ |Cη| := (hCη (mem_range_self x)).trans (le_abs_self _)
    rw [show err x = η x * trunc k hk (w x) * dot (F x) (H₁ x + H₂ x) from rfl, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hηx (abs_trunc_le_height k hk (w x)) (abs_nonneg _) (abs_nonneg _))
      hprod (abs_nonneg _) (mul_nonneg (abs_nonneg _) hk.le)
  have hErrK (N) : Integrable err (μN N) := by
    have hDomN : ∀ᵐ x ∂μN N, |err x| ≤ dom x := ae_mono (hμN N) hDom
    refine (hDomi N).mono' ?_ (hDomN.mono fun x hx => by rwa [Real.norm_eq_abs])
    have hw := (hv₁.sub hv₂)
    have hdot := continuous_dot.comp_aestronglyMeasurable
      (hFm.prodMk ((hH₁.add hH₂).mono_measure hμ))
    exact ((hη.choose_spec.continuous.aestronglyMeasurable.mul
      ((continuous_trunc k hk).comp_aestronglyMeasurable hw)).mul hdot).mono_measure (hμN N)
  have hErr0 : K.indicator err = err := by
    refine indicator_eq_self.2 (Function.support_subset_iff'.2 fun x hx => ?_)
    simp [err, image_eq_zero_of_notMem_tsupport hx]
  have hErri (N) : IntegrableOn err (band N) := by
    rw [← hErr0]
    refine (integrable_indicator_iff hηc.isClosed.measurableSet).2 ?_
    change Integrable err ((volume.restrict (band N)).restrict K)
    rw [Measure.restrict_restrict hηc.isClosed.measurableSet]
    exact hErrK N
  have hErrEq (N) : ∫ x in band N, err x = ∫ x, err x ∂μN N := by
    conv_lhs => rw [← hErr0]
    rw [integral_indicator hηc.isClosed.measurableSet, Measure.restrict_restrict
        hηc.isClosed.measurableSet]
  have hDomL : Tendsto (fun N : Ici (1 : ℝ) => (1 / (N : ℝ)) * ∫ x, dom x ∂μN N)
      atTop (𝓝 0) := by
    have h := (((hL₀.const_mul Λ).add hL₁).add hL₂).const_mul Aη
    simp only [mul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall fun N => ?_)
    change _ = (1 / (N : ℝ)) * ∫ x, Aη * (Λ * (L x * Gp x) + e₁ x * G x + e₂ x * G x) ∂μN N
    have hsum : Integrable (fun x => Λ * (L x * Gp x) + e₁ x * G x) (μN N) :=
      ((hI₀ N).const_mul Λ).add (hI₁ N)
    rw [integral_const_mul, integral_add hsum (hI₂ N),
      integral_add ((hI₀ N).const_mul Λ) (hI₁ N), integral_const_mul]
    ring
  have hErrL : Tendsto (fun N : Ici (1 : ℝ) => (1 / (N : ℝ)) * ∫ x in band N, err x)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDomL
      (fun N => abs_nonneg _) (fun N => ?_)
    rw [hErrEq, abs_mul, abs_of_nonneg (one_div_nonneg.mpr (zero_le_one.trans N.2))]
    exact mul_le_mul_of_nonneg_left
      ((abs_integral_le_integral_abs).trans (integral_mono_ae (hErrK N).abs (hDomi N)
        (ae_mono (hμN N) hDom))) (one_div_nonneg.mpr (zero_le_one.trans N.2))
  exact ⟨hErri, hErrL⟩

/-- `localprop#casea`: in the polar alternative the shifted ratio test
gives `(eq:caseA)`, whose band integral tends to zero. On the patch this gives integrability
and the comparison inequality. Both limiting integrands vanish off the cutoff support. -/
theorem localprop.casea {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (mSeq : Fin 2 → ℕ → Radon.LocalSigned Q) (vSeq : Fin 2 → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ)
    (hset : IsRatioSetting Q p hp hpn b 2 (by omega) mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (m : Radon.LocalSigned Q) (hm : IsLocalFluxLimitMeasure Q mSeq m) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    (∃ P : Set Q, MeasurableSet P ∧ IsPolar p (Subtype.val '' P) ∧ m.pos Pᶜ = 0 ∧ m.neg Pᶜ = 0) →
    ∀ (k : ℝ) (hk : 0 < k) (η : (Fin n → ℝ) → ℝ), (∀ x, 0 ≤ η x) →
      (∃ C : ℝ≥0, LipschitzWith C η) → HasCompactSupport η → tsupport η ⊆ Q' →
      let w := fun x => v₁ x - v₂ x
      let F := fun x => b x (H₁ x) - b x (H₂ x)
      let first := fun x => η x * (if |w x| < k then dot (F x) (H₁ x - H₂ x) else 0)
      let second := fun x => trunc k hk (w x) * dot (F x) (WithLp.ofLp (smoothGradient η x))
      let cutoff := fun (N : Ici (1 : ℝ)) x =>
        evenCutoffN N (zero_lt_one.trans_le N.2) (ratioS v₁ v₂ cStar x)
      let band := fun (N : Ici (1 : ℝ)) => ratioBand Q' v₁ v₂ cStar N N.2
      let err := fun x => η x * trunc k hk (w x) * dot (F x) (H₁ x + H₂ x)
      (∀ N,
        IntegrableOn (fun x => cutoff N x * first x) (Q' : Set (Fin n → ℝ)) ∧
        IntegrableOn (fun x => cutoff N x * second x) (Q' : Set (Fin n → ℝ)) ∧
        IntegrableOn err (band N) ∧
        (∫ x in (Q' : Set (Fin n → ℝ)), cutoff N x * first x) +
          (∫ x in (Q' : Set (Fin n → ℝ)), cutoff N x * second x) =
            (1 / (N : ℝ)) * ∫ x in band N, err x) ∧
      Tendsto (fun N : Ici (1 : ℝ) => (1 / (N : ℝ)) * ∫ x in band N, err x) atTop (𝓝 0) ∧
      IntegrableOn first (Q : Set (Fin n → ℝ)) ∧ IntegrableOn second (Q : Set (Fin n → ℝ)) ∧
      (∫ x in (Q : Set (Fin n → ℝ)), first x) + (∫ x in (Q : Set (Fin n → ℝ)), second x) ≤ 0 := by
  classical
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro hpolar k hk η hη₀ hη hηc hηQ w F first second cutoff band err
  let μ := volume.restrict (Q' : Set (Fin n → ℝ))
  let S := ratioS v₁ v₂ cStar
  have hsub : (Q' : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hset.closure_subset
  have hμ : μ ≤ volume.restrict (Q : Set (Fin n → ℝ)) := Measure.restrict_mono hsub le_rfl
  have hband (N) : band N ⊆ (Q' : Set (Fin n → ℝ)) := fun _ hx => hx.1
  obtain ⟨hErri, hErrL⟩ := casea_band_error Q p hp hpn b A E mSeq vSeq v₁ v₂ H₁ H₂
    Q' u₁ u₂ cStar hset hAE m hm hpolar k hk η hη hηc hηQ
  obtain ⟨ν, Λ, hν, hνΛ, hb, ω, heq, hA, hE, hAhom, hbdd, hant, hnon, hr, hI⟩ := hAE
  have hi₁ := (hset.limit₁.choose_spec.2.1 1 le_rfl (by linarith [(sStar_spec n p hp hpn).1])).1
  have hi₂ := (hset.limit₂.choose_spec.2.1 1 le_rfl (by linarith [(sStar_spec n p hp hpn).1])).1
  have hv₁ := ((locallyIntegrableOn_of_memLpLoc hi₁.1).aestronglyMeasurable).mono_measure hμ
  have hv₂ := ((locallyIntegrableOn_of_memLpLoc hi₂.1).aestronglyMeasurable).mono_measure hμ
  have hSecond : IntegrableOn second (Q : Set (Fin n → ℝ)) := by
    have hc₁ := (lem_cv_local Q p hp hpn b 2 (by omega) mSeq vSeq hset.localFlux hset.nonneg
      hset.recession m hm 0 v₁ H₁ hset.limit₁).2.1 η hη hηc (hηQ.trans hsub)
    have hc₂ := (lem_cv_local Q p hp hpn b 2 (by omega) mSeq vSeq hset.localFlux hset.nonneg
      hset.recession m hm 1 v₂ H₂ hset.limit₂).2.1 η hη hηc (hηQ.trans hsub)
    have hF : IntegrableOn (fun x => dot (F x) (WithLp.ofLp (smoothGradient η x))) (Q : Set (Fin
        n → ℝ)) := by
      have hi : Integrable (fun x => dot (b x (H₁ x)) (WithLp.ofLp (smoothGradient η x)) -
          dot (b x (H₂ x)) (WithLp.ofLp (smoothGradient η x))) (volume.restrict (Q : Set (Fin n
              → ℝ))) :=
        hc₁.1.sub hc₂.1
      exact hi.congr (ae_of_all _ fun x => (dot_sub_left ..).symm)
    have hm₁ := (locallyIntegrableOn_of_memLpLoc hi₁.1).aestronglyMeasurable
    have hm₂ := (locallyIntegrableOn_of_memLpLoc hi₂.1).aestronglyMeasurable
    refine (hF.norm.const_mul k).mono'
      (((continuous_trunc k hk).comp_aestronglyMeasurable (hm₁.sub hm₂)).mul
          hF.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [show second x = trunc k hk (w x) * dot (F x) (WithLp.ofLp (smoothGradient η x)) from
        rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right (abs_trunc_le_height k hk (w x)) (norm_nonneg _)
  have hSec : Integrable second μ := hSecond.mono_set hsub
  have hcut01 (N : Ici (1 : ℝ)) (x) : 0 ≤ cutoff N x ∧ cutoff N x ≤ 1 :=
    cutoff_between N (zero_lt_one.trans_le N.2) _
  have hcutMeas (N : Ici (1 : ℝ)) : AEStronglyMeasurable (cutoff N) μ := by
    have hc : Continuous (evenCutoffN N (zero_lt_one.trans_le N.2)) := by
      unfold evenCutoffN evenCutoff ramp
      fun_prop
    exact hc.comp_aestronglyMeasurable
      ((hv₁.add (aestronglyMeasurable_const (b := cStar))).add
        (hv₂.add (aestronglyMeasurable_const (b := cStar))))
  have hSecN (N : Ici (1 : ℝ)) : Integrable (fun x => cutoff N x * second x) μ :=
    hSec.norm.mono' ((hcutMeas N).mul hSec.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_of_nonneg (hcut01 N x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hcut01 N x).2)
  have hcutEv (x) : ∀ᶠ N in atTop, cutoff N x = 1 := by
    have htop : Tendsto (fun N : Ici (1 : ℝ) => (N : ℝ)) atTop atTop :=
      tendsto_comp_val_Ici_atTop.mpr tendsto_id
    filter_upwards [htop.eventually (eventually_ge_atTop |S x|)] with N hN
    exact (evenCutoff_spec N N (zero_lt_one.trans_le N.2) (zero_lt_one.trans_le N.2)).2.1 _ hN
  have hSecL : Tendsto (fun N => ∫ x, cutoff N x * second x ∂μ) atTop (𝓝 (∫ x, second x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖second x‖)
      (Eventually.of_forall fun N => (hSecN N).aestronglyMeasurable)
      (Eventually.of_forall fun N => ae_of_all _ fun x => ?_) hSec.norm
      (ae_of_all _ fun x => tendsto_const_nhds.congr' ((hcutEv x).mono fun N hx => by
        change second x = cutoff N x * second x
        rw [hx, one_mul]))
    rw [norm_mul, Real.norm_of_nonneg (hcut01 N x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hcut01 N x).2
  have hTest (N : Ici (1 : ℝ)) :
      Integrable (fun x => cutoff N x * first x) μ ∧
      (∫ x, cutoff N x * first x ∂μ) + (∫ x, cutoff N x * second x ∂μ) =
        (1 / (N : ℝ)) * ∫ x in band N, err x := by
    have ht := (lem_setup Q p hp hpn b 2 (by omega) mSeq vSeq
      v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset).2.2 N N.2 η hη hηc hηQ
        (fun _ => 1) ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩ (trunc k hk)
        ⟨1, T4_lipschitzWith_trunc k hk⟩
    obtain ⟨⟨hi₁, h₁⟩, ⟨hi₂, h₂⟩⟩ := ht.2.2.2.2 m hm hpolar
    have hbandMeas : NullMeasurableSet (band N) μ := by
      have hsm : AEStronglyMeasurable S μ := (hv₁.add aestronglyMeasurable_const).add
        (hv₂.add aestronglyMeasurable_const)
      exact Q'.isOpen.measurableSet.nullMeasurableSet.inter
        ((nullMeasurableSet_lt aemeasurable_const hsm.aemeasurable).inter
          (nullMeasurableSet_lt hsm.aemeasurable aemeasurable_const))
    have hErrInd : Integrable ((band N).indicator err) μ := by
      refine (integrable_indicator_iff₀ hbandMeas).2 ?_
      change Integrable err ((volume.restrict (Q' : Set (Fin n → ℝ))).restrict (band N))
      rw [Measure.restrict_restrict_of_subset (hband N)]
      exact hErri N
    have hProd (x : Fin n → ℝ) :
        dot (F x)
          ((cutoff N x * trunc k hk (w x)) • WithLp.ofLp (smoothGradient η x) -
            ((1 / (N : ℝ)) * (band N).indicator (fun _ => (1 : ℝ)) x *
              η x * trunc k hk (w x)) • (H₁ x + H₂ x) +
            (η x * cutoff N x) • ((deriv (trunc k hk) (w x)) • (H₁ x - H₂ x))) =
          cutoff N x * first x + cutoff N x * second x -
            (1 / (N : ℝ)) * (band N).indicator err x := by
      simp only [dot_add_right, ← dot_sub_right, dot_smul, T4_deriv_trunc, first, second]
      by_cases hw : |w x| < k
      · by_cases hx : x ∈ band N <;>
          simp only [indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true,
            ite_eq_left hw, err, dot_add_right, mul_one, mul_zero] <;> ring
      · by_cases hx : x ∈ band N <;>
          simp only [indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true,
            ite_eq_right hw, err, dot_add_right, mul_one, mul_zero] <;> ring
    let P := fun x => (cutoff N x * trunc k hk (w x)) • WithLp.ofLp (smoothGradient η x) -
      ((1 / (N : ℝ)) * (band N).indicator (fun _ => (1 : ℝ)) x *
        η x * trunc k hk (w x)) • (H₁ x + H₂ x) +
      (η x * cutoff N x) • ((deriv (trunc k hk) (w x)) • (H₁ x - H₂ x))
    have hA₁ : Integrable (fun x => dot (b x (H₁ x)) (P x)) μ := by
      change IntegrableOn _ (Q' : Set (Fin n → ℝ))
      simpa only [P, ratioXi, ratioZeta, ratioU_sub_ratioV, w, cutoff, band,
        mul_one, one_mul, deriv_const', zero_mul, zero_smul, zero_add] using hi₁
    have hA₂ : Integrable (fun x => dot (b x (H₂ x)) (P x)) μ := by
      change IntegrableOn _ (Q' : Set (Fin n → ℝ))
      simpa only [P, ratioXi, ratioZeta, ratioU_sub_ratioV, w, cutoff, band,
        mul_one, one_mul, deriv_const', zero_mul, zero_smul, zero_add] using hi₂
    have hZ₁ : (∫ x, dot (b x (H₁ x)) (P x) ∂μ) = 0 := by
      change (∫ x in (Q' : Set (Fin n → ℝ)), _) = 0
      simpa only [P, ratioXi, ratioZeta, ratioU_sub_ratioV, w, cutoff, band,
        mul_one, one_mul, deriv_const', zero_mul, zero_smul, zero_add] using h₁
    have hZ₂ : (∫ x, dot (b x (H₂ x)) (P x) ∂μ) = 0 := by
      change (∫ x in (Q' : Set (Fin n → ℝ)), _) = 0
      simpa only [P, ratioXi, ratioZeta, ratioU_sub_ratioV, w, cutoff, band,
        mul_one, one_mul, deriv_const', zero_mul, zero_smul, zero_add] using h₂
    have hpoint : (fun x => dot (b x (H₁ x)) (P x) - dot (b x (H₂ x)) (P x)) =
        (fun x => cutoff N x * first x + cutoff N x * second x -
          (1 / (N : ℝ)) * (band N).indicator err x) := by
      funext x
      rw [← dot_sub_left]
      exact hProd x
    have hTestI : Integrable (fun x => cutoff N x * first x + cutoff N x * second x -
        (1 / (N : ℝ)) * (band N).indicator err x) μ := by
      rw [← hpoint]
      exact hA₁.sub hA₂
    have hTestE : (∫ x, (cutoff N x * first x + cutoff N x * second x -
        (1 / (N : ℝ)) * (band N).indicator err x) ∂μ) = 0 := by
      rw [← hpoint, integral_sub hA₁ hA₂, hZ₁, hZ₂, sub_zero]
    have hFirstN : Integrable (fun x => cutoff N x * first x) μ := by
      have hh := (hTestI.add (hErrInd.const_mul (1 / (N : ℝ)))).sub (hSecN N)
      exact hh.congr (ae_of_all _ fun x => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
    have hadd : Integrable (fun x => cutoff N x * first x + cutoff N x * second x) μ :=
      hFirstN.add (hSecN N)
    rw [integral_sub hadd (hErrInd.const_mul (1 / (N : ℝ))),
      integral_add hFirstN (hSecN N), integral_const_mul, integral_indicator₀ hbandMeas] at hTestE
    change _ - (1 / (N : ℝ)) * (∫ x, err x ∂(volume.restrict (Q' : Set (Fin n → ℝ))).restrict
        (band N)) = 0 at hTestE
    rw [Measure.restrict_restrict_of_subset (hband N)] at hTestE
    exact ⟨hFirstN, sub_eq_zero.mp hTestE⟩
  refine ⟨fun N => ⟨(hTest N).1, hSecN N, hErri N, (hTest N).2⟩, hErrL, ?_⟩
  have hfirst₀ : 0 ≤ᵐ[μ] first := by
    filter_upwards [ae_mono hμ hb.2.2.2.2] with x hx
    dsimp [first]
    refine mul_nonneg (hη₀ x) ?_
    split_ifs
    · exact (mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg _) _)).trans (hx 0 (H₁ x) (H₂ x)).2
    · exact le_rfl
  have hAconv : Tendsto (fun N => ∫ x, cutoff N x * first x ∂μ) atTop (𝓝 (-(∫ x, second x ∂μ)))
      := by
    simpa only [zero_sub] using (hErrL.sub hSecL).congr'
      (Eventually.of_forall fun N => by rw [← (hTest N).2, add_sub_cancel_right])
  obtain ⟨hAi, hAle⟩ := fatou_comparison (fun N => (hTest N).1)
    (fun N => hfirst₀.mono fun x hx => mul_nonneg (hcut01 N x).1 hx) hfirst₀
    (ae_of_all _ fun x => (hcutEv x).mono fun N hx => by change _ = _ * _; rw [hx, one_mul]) hAconv
  have hf0 : ∀ x, x ∉ (Q' : Set (Fin n → ℝ)) → first x = 0 := by
    intro x hx
    simp [first, image_eq_zero_of_notMem_tsupport (fun h => hx (hηQ h))]
  have hs0 : ∀ x, x ∉ (Q' : Set (Fin n → ℝ)) → second x = 0 := by
    intro x hx
    have h : WithLp.ofLp (smoothGradient η x) = 0 := by
      funext j
      change fderiv ℝ η x (Pi.single j 1) = 0
      rw [fderiv_eq_zero_of_notMem hηQ hx]
      rfl
    simp [second, h, dot]
  refine ⟨(show IntegrableOn first (Q' : Set (Fin n → ℝ)) volume from hAi).of_forall_sdiff_eq_zero
    Q.isOpen.measurableSet (fun x hx => hf0 x hx.2), hSecond, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hsub (fun x hx =>
      hf0 x hx.2),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hsub (fun x hx =>
        hs0 x hx.2)]
  linarith only [hAle]

end PLaplace.Paper

end
