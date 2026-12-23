/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Potential.Riesz
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Measure
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.LocalizedTests
import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests

/-! # Potential: Cap Energy -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

private theorem memLpLoc_gradient_sub_one {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 2 < p) {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : MemLpLoc D p (by linarith) G) : MemLpLoc D (p - 1) (by linarith) G := by
  intro V hVc hVD
  let : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  exact (hG V hVc hVD).mono_exponent (ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one))

private theorem integrableOn_len_rpow {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {r : ℝ} {hr : 1 ≤ r} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : MemLpLoc Q r hr F) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKQ : K ⊆ (Q : Set (Fin n → ℝ))) :
    IntegrableOn (fun x => len (F x) ^ r) K := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h := (memLp_len (memLp_of_isCompact hF hK hKQ)).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr0.le] at h
  exact h.congr (ae_of_all _ fun x => by
    change ‖len (F x)‖ ^ r = len (F x) ^ r
    rw [Real.norm_of_nonneg (len_nonneg _)])

private theorem cap_value_of_finite (a : EReal) (hbot : a ≠ ⊥) (htop : a ≠ ⊤) (k : ℝ) :
    (min a (k : EReal)).toReal = min a.toReal k := by
  have ha := EReal.coe_toReal htop hbot
  rcases le_total a.toReal k with h | h
  · have h' : a ≤ (k : EReal) := ha ▸ EReal.coe_le_coe_iff.mpr h
    rw [min_eq_left h', min_eq_left h]
  · have h' : (k : EReal) ≤ a := ha ▸ EReal.coe_le_coe_iff.mpr h
    rw [min_eq_right h', EReal.toReal_coe, min_eq_right h]

private theorem cap_value_le (a : EReal) (k : ℝ) (hk : 0 ≤ k) :
    (min a (k : EReal)).toReal ≤ k := by
  by_cases ha : a = ⊥
  · simpa only [ha, min_eq_left bot_le, EReal.toReal_bot] using hk
  · have h := Testing.KT2_coe_cap ha k
    exact EReal.coe_le_coe_iff.mp (h.trans_le (min_le_right _ _))

private theorem weighted_cap_energy {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b) (u : (Fin n → ℝ) → EReal)
    (hu : IsSuperharmonic Q p hp hpn b ⟨ν, Λ, hb⟩ u)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G)
    (hGpm : MemLpLoc Q (p - 1) (by linarith) G)
    (hcval : ∀ k : ℝ, (fun x => (min (u x) (k : EReal)).toReal)
      =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => min (u x).toReal k))
    (hsym : ∀ (k : ℝ) (hk : 0 < k) {H : (Fin n → ℝ) → (Fin n → ℝ)},
      MemSobolevLoc Q p (by linarith) (fun x => (min (u x) (k : EReal)).toReal) H →
      MemSobolevLoc Q p (by linarith) (fun x => trunc k hk (u x).toReal)
        (fun x => if |(min (u x) (k : EReal)).toReal| < k then H x else 0)) :
    (∀ ζ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ ζ x) →
      ∃ c : ℝ, 0 ≤ c ∧
        ∀ (k : ℝ) (hk : 1 ≤ k) (H J : (Fin n → ℝ) → (Fin n → ℝ)),
          let v := fun x => (min (u x) (k : EReal)).toReal
          MemSobolevLoc Q p (by linarith) v H →
          MemSobolevLoc Q p (by linarith) (fun x => trunc k (zero_lt_one.trans_le hk) (u
              x).toReal) J →
          let A := fun x => ζ x * len (J x) ^ p
          let B := fun x => ζ x * len (H x) ^ p
          let F := fun x => (k - v x) * len (G x) ^ (p - 1) *
            len (fun i => fderiv ℝ ζ x (Pi.single i 1))
          IntegrableOn A (Q : Set (Fin n → ℝ)) ∧ IntegrableOn B (Q : Set (Fin n → ℝ)) ∧
          IntegrableOn F (Q : Set (Fin n → ℝ)) ∧
          ν * (∫ x in (Q : Set (Fin n → ℝ)), A x) ≤ ν * (∫ x in (Q : Set (Fin n → ℝ)), B x) ∧
          ν * (∫ x in (Q : Set (Fin n → ℝ)), B x) ≤ Λ * (∫ x in (Q : Set (Fin n → ℝ)), F x) ∧
          Λ * (∫ x in (Q : Set (Fin n → ℝ)), F x) ≤ c * (1 + k)) := by
  have hp1 : 1 < p := by linarith
  have hν : 0 < ν := hb.2.1
  have hΛ : 0 ≤ Λ := zero_le_one.trans hb.2.2.2.1
  obtain ⟨_, hcaps, _, _⟩ := thm_potential.riesz Q p hp hpn b ⟨ν, Λ, hb⟩ u hu
  intro ζ hζ hζc hζQ hζ0
  let Dζ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ ζ x (Pi.single i 1)
  have hK : IsCompact (tsupport ζ) := hζc
  have hDζ : Continuous Dζ :=
    continuous_pi fun i => (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDζ0 : ∀ x, x ∉ tsupport ζ → Dζ x = 0 := by
    intro x hx
    funext i
    simp only [Dζ, fderiv_of_notMem_tsupport ℝ hx, zero_apply, Pi.zero_apply]
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, m ≤ 0 ∧ ∀ x ∈ tsupport ζ, (m : EReal) ≤ u x := by
    by_cases hKne : (tsupport ζ).Nonempty
    · obtain ⟨m, hm⟩ := Testing.KT2_exists_lower hu.2.1 hu.1 hK hKne hζQ
      exact ⟨min m 0, min_le_right _ _, fun x hx =>
        (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans (hm x hx)⟩
    · exact ⟨0, le_rfl, fun x hx => (hKne ⟨x, hx⟩).elim⟩
  let L : (Fin n → ℝ) → ℝ := fun x => len (G x) ^ (p - 1) * len (Dζ x)
  have hL0 : ∀ x, 0 ≤ L x := fun x => mul_nonneg (Real.rpow_nonneg (len_nonneg _) _)
      (len_nonneg _)
  have hLK : IntegrableOn L (tsupport ζ) :=
    (integrableOn_len_rpow hGpm hK hζQ).mul_continuousOn
      (continuous_len.comp hDζ).continuousOn hK
  have hL : IntegrableOn L (Q : Set (Fin n → ℝ)) :=
    hLK.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => by
      simp only [L, hDζ0 x hx.2, len_zero, mul_zero]
  let c := Λ * ((1 - m) * ∫ x in (Q : Set (Fin n → ℝ)), L x)
  refine ⟨c, mul_nonneg hΛ (mul_nonneg (by linarith) (integral_nonneg hL0)), ?_⟩
  intro k hk H J v hH hJ A B F
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hvk : ∀ x, v x ≤ k := fun x => cap_value_le (u x) k hk0.le
  have hvm : ∀ x ∈ tsupport ζ, m ≤ v x := fun x hx =>
    (Testing.KT2_cap_bounds (hm x hx) (hm0.trans hk0.le)).1
  have hw : MemSobolevLoc Q p hp1.le (fun x => k - v x) (fun x => -H x) := by
    simpa only [sub_eq_neg_add] using Testing.KT3_memSobolevLoc_add_const (memSobolevLoc_neg hH) k
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun x => ζ x • (-H x) + (k - v x) • Dζ x
  have hψ := smooth_mul_locJet hw hζ hζc
  have hζ0off : ∀ x, x ∉ tsupport ζ → ζ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hΨ0 : ∀ x, x ∉ tsupport ζ → Ψ x = 0 := by
    intro x hx
    simp only [Ψ, hζ0off x hx, hDζ0 x hx, zero_smul, smul_zero, zero_add]
  have hψ0 : ∀ x, x ∉ tsupport ζ → ζ x * (k - v x) = 0 := fun x hx => by
    rw [hζ0off x hx, zero_mul]
  have hΨLp : MemLp Ψ (ENNReal.ofReal p) volume :=
    memLp_of_restrict hK.measurableSet (memLp_of_isCompact hψ.2.1 hK hζQ) hΨ0
  have hψLp : MemLp (fun x => ζ x * (k - v x)) (ENNReal.ofReal p) volume :=
    memLp_of_restrict hK.measurableSet (memLp_of_isCompact hψ.1 hK hζQ) hψ0
  have hstr : Positive.StructureOn Q p ν Λ b := by
    refine ⟨hp1, hb.1, ?_⟩
    filter_upwards [(fieldlem Q p hp hpn ν Λ b hb).1, hb.2.2.2.2] with x hx hg
    exact fun z => ⟨hx.2 z, (hg z z z).1⟩
  obtain ⟨H', hH', hsign⟩ := hcaps k
  have hstrFlux := Positive.SR4_memLpLoc_flux hΛ hstr (memLpLoc_gradient_sub_one hp hH'.2.1)
  have hsup : Positive.IsSupersolution Q p b v H := by
    apply isSupersolution_congr (G := H')
    · exact ⟨hp1.le, hH', fun φ hφ hc hs h0 =>
        ⟨integrable_flux hstrFlux hφ hc hs, hsign φ hφ hc hs h0⟩⟩
    · exact weakGradient_ae_eq_of_memLpLoc hH' hH
  have hpexp : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  obtain ⟨hIΨ, hSΨ⟩ := integral_dot_nonneg_of_jet hp1 hsup.2.2
    (fun S hS hSQ => memLp_flux_on_compact hstr hΛ hH.2.1 hS hSQ) hK hζQ
    (fun x => mul_nonneg (hζ0 x) (sub_nonneg.mpr (hvk x))) hψ0 hΨ0
    (hψLp.locallyIntegrable hpexp) hΨLp hψ.2.2
  have hmul (ζJ : (Fin n → ℝ) → (Fin n → ℝ)) (hζJ : MemLpLoc Q p hp1.le ζJ) :
      IntegrableOn (fun x => ζ x * len (ζJ x) ^ p) (Q : Set (Fin n → ℝ)) := by
    have h := (integrableOn_len_rpow hζJ hK hζQ).continuousOn_mul hζ.continuous.continuousOn hK
    exact h.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => by
      rw [hζ0off x hx.2, zero_mul]
  have hA : IntegrableOn A (Q : Set (Fin n → ℝ)) := hmul J hJ.2.1
  have hB : IntegrableOn B (Q : Set (Fin n → ℝ)) := hmul H hH.2.1
  have hFdom : ∀ x, 0 ≤ F x ∧ F x ≤ (k - m) * L x := by
    intro x
    have hF0 : 0 ≤ F x := mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (hvk x)) (Real.rpow_nonneg (len_nonneg _) _)) (len_nonneg _)
    refine ⟨hF0, ?_⟩
    by_cases hx : x ∈ tsupport ζ
    · change (k - v x) * len (G x) ^ (p - 1) * len (Dζ x) ≤ _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hvm x hx) _) (hL0 x)
    · change (k - v x) * len (G x) ^ (p - 1) * len (Dζ x) ≤ _
      rw [hDζ0 x hx, len_zero, mul_zero]
      exact mul_nonneg (sub_nonneg.mpr (hm0.trans hk0.le)) (hL0 x)
  have hVa : AEStronglyMeasurable v (volume.restrict (tsupport ζ)) :=
    (memLp_of_isCompact hH.1 hK hζQ).aestronglyMeasurable
  have hFa : AEStronglyMeasurable F (volume.restrict (tsupport ζ)) := by
    have he : F = fun x => (k - v x) * L x := by funext x; exact mul_assoc _ _ _
    rw [he]
    exact (aestronglyMeasurable_const.sub hVa).mul hLK.aestronglyMeasurable
  have hFK : IntegrableOn F (tsupport ζ) :=
    (hLK.const_mul (k - m)).mono' hFa (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hFdom x).1]
      exact (hFdom x).2)
  have hF : IntegrableOn F (Q : Set (Fin n → ℝ)) :=
    hFK.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => by
      change (k - v x) * len (G x) ^ (p - 1) * len (Dζ x) = 0
      rw [hDζ0 x hx.2, len_zero, mul_zero]
  have hHJ := weakGradient_ae_eq_of_memLpLoc hJ (hsym k hk0 hH)
  have hAB : A ≤ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] B := by
    filter_upwards [hHJ] with x hx
    have hm : len (J x) ≤ len (H x) := by
      rw [hx]
      split_ifs
      · exact le_rfl
      · rw [len_zero]
        exact len_nonneg _
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (len_nonneg _) hm (zero_le_one.trans
        hp1.le)) (hζ0 x)
  have hmin : LipschitzWith 1 (fun t : ℝ => min t k) := LipschitzWith.id.min_const k
  have hjet := ((lem_chain Q p hp hpn).2.1 (fun x => (u x).toReal) G hG).1 1 _ hmin
  have hjet' := Testing.KT3_memSobolevLoc_congr_fun hjet (hcval k).symm
  have hHG := weakGradient_ae_eq_of_memLpLoc hH hjet'
  have hpt : (fun x => ν * B x) ≤ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
      fun x => Λ * F x - dot (b x (H x)) (Ψ x) := by
    filter_upwards [hstr.2.2, hHG] with x hx he
    have hlen : len (H x) ≤ len (G x) := by
      rw [he, len_smul]
      have hd := norm_deriv_le_of_lipschitz (x₀ := (u x).toReal) hmin
      rw [Real.norm_eq_abs, NNReal.coe_one] at hd
      exact (mul_le_mul_of_nonneg_right hd (len_nonneg _)).trans_eq (one_mul _)
    have hco := mul_le_mul_of_nonneg_left (hx (H x)).1 (hζ0 x)
    have hgr := (hx (H x)).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (len_nonneg _) hlen (by linarith)) hΛ)
    have hdot := (le_abs_self (dot (b x (H x)) (Dζ x))).trans
      ((abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right hgr (len_nonneg _)))
    have ht := mul_le_mul_of_nonneg_left hdot (sub_nonneg.mpr (hvk x))
    have hΨx : dot (b x (H x)) (Ψ x) =
        -(ζ x * dot (b x (H x)) (H x)) + (k - v x) * dot (b x (H x)) (Dζ x) := by
      dsimp only [Ψ]
      rw [← neg_one_smul ℝ (H x), dot_add_right, dot_smul, dot_smul, dot_smul]
      ring
    change ν * (ζ x * len (H x) ^ p) ≤
      Λ * ((k - v x) * len (G x) ^ (p - 1) * len (Dζ x)) - _
    rw [hΨx]
    calc ν * (ζ x * len (H x) ^ p) = ζ x * (ν * len (H x) ^ p) := by ring
      _ ≤ ζ x * dot (b x (H x)) (H x) := hco
      _ ≤ Λ * ((k - v x) * len (G x) ^ (p - 1) * len (Dζ x)) -
          (-(ζ x * dot (b x (H x)) (H x)) + (k - v x) * dot (b x (H x)) (Dζ x)) := by
        linear_combination ht
  have hEnergy := integral_mono_ae (hB.const_mul ν) ((hF.const_mul Λ).sub hIΨ) hpt
  change (∫ x in (Q : Set (Fin n → ℝ)), ν * B x) ≤
    ∫ x in (Q : Set (Fin n → ℝ)), Λ * F x - dot (b x (H x)) (Ψ x) at hEnergy
  rw [integral_const_mul, integral_sub (hF.const_mul Λ) hIΨ, integral_const_mul] at hEnergy
  have hlim := integral_mono_ae hF (hL.const_mul (k - m)) (ae_of_all _ fun x => (hFdom x).2)
  rw [integral_const_mul] at hlim
  refine ⟨hA, hB, hF, mul_le_mul_of_nonneg_left (integral_mono_ae hA hB hAB) hν.le,
    hEnergy.trans (sub_le_self _ hSΨ), ?_⟩
  have hkM : k - m ≤ (1 - m) * (1 + k) := by
    nlinarith only [mul_nonneg (neg_nonneg.mpr hm0) hk0.le]
  calc Λ * (∫ x in (Q : Set (Fin n → ℝ)), F x) ≤
        Λ * ((k - m) * ∫ x in (Q : Set (Fin n → ℝ)), L x) := mul_le_mul_of_nonneg_left hlim hΛ
    _ ≤ Λ * (((1 - m) * (1 + k)) * ∫ x in (Q : Set (Fin n → ℝ)), L x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkM (integral_nonneg hL0)) hΛ
    _ = c * (1 + k) := by dsimp only [c]; ring

/-- `thm:potential#cap-energy` (using the cap and chain rules). Every positive
symmetric truncation is locally Sobolev. Testing a real upper cap gives the weighted linear
energy bound at heights at least one, and hence the unweighted bound on every interior compact
set. The inequalities hold for any weak gradients of the indicated functions. -/
theorem thm_potential.cap_energy {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b) (u : (Fin n → ℝ) → EReal)
    (hu : IsSuperharmonic Q p hp hpn b ⟨ν, Λ, hb⟩ u)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G) :
    (∀ (k : ℝ) (hk : 0 < k), ∃ J : (Fin n → ℝ) → (Fin n → ℝ),
      MemSobolevLoc Q p (by linarith) (fun x => trunc k hk (u x).toReal) J) ∧
    (∀ ζ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ ζ x) →
      ∃ c : ℝ, 0 ≤ c ∧
        ∀ (k : ℝ) (hk : 1 ≤ k) (H J : (Fin n → ℝ) → (Fin n → ℝ)),
          let v := fun x => (min (u x) (k : EReal)).toReal
          MemSobolevLoc Q p (by linarith) v H →
          MemSobolevLoc Q p (by linarith) (fun x => trunc k (zero_lt_one.trans_le hk) (u
              x).toReal) J →
          let A := fun x => ζ x * len (J x) ^ p
          let B := fun x => ζ x * len (H x) ^ p
          let F := fun x => (k - v x) * len (G x) ^ (p - 1) *
            len (fun i => fderiv ℝ ζ x (Pi.single i 1))
          IntegrableOn A (Q : Set (Fin n → ℝ)) ∧ IntegrableOn B (Q : Set (Fin n → ℝ)) ∧
          IntegrableOn F (Q : Set (Fin n → ℝ)) ∧
          ν * (∫ x in (Q : Set (Fin n → ℝ)), A x) ≤ ν * (∫ x in (Q : Set (Fin n → ℝ)), B x) ∧
          ν * (∫ x in (Q : Set (Fin n → ℝ)), B x) ≤ Λ * (∫ x in (Q : Set (Fin n → ℝ)), F x) ∧
          Λ * (∫ x in (Q : Set (Fin n → ℝ)), F x) ≤ c * (1 + k)) ∧
    (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ) (hk : 0 < k), 1 ≤ k →
        ∀ J : (Fin n → ℝ) → (Fin n → ℝ),
          MemSobolevLoc Q p (by linarith) (fun x => trunc k hk (u x).toReal) J →
          (∫ x in K, len (J x) ^ p) ≤ C * (1 + k)) := by
  have hp1 : 1 < p := by linarith
  have hν : 0 < ν := hb.2.1
  have hpm : 1 ≤ p - 1 := by linarith
  obtain ⟨_, hcaps, hfin, ⟨G', hG'⟩, _, _⟩ := thm_potential.riesz Q p hp hpn b ⟨ν, Λ, hb⟩ u hu
  have hh : p - 1 < sStar n p hp hpn := by
    have hn1 : 0 < (n : ℝ) - 1 := by linarith
    unfold sStar
    rw [lt_div_iff₀ hn1]
    nlinarith only [show 0 < p - 1 by linarith]
  have hGpm : MemLpLoc Q (p - 1) hpm G := by
    have hae := weakGradient_ae_eq_of_memLpLoc (hG' (p - 1) hpm hh) hG
    intro V hVc hVQ
    exact ((hG' (p - 1) hpm hh).2.1 V hVc hVQ).ae_eq
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ) hae)
  have hcval : ∀ k : ℝ, (fun x => (min (u x) (k : EReal)).toReal)
      =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => min (u x).toReal k) := by
    intro k
    filter_upwards [hfin, ae_restrict_mem Q.isOpen.measurableSet] with x hx hxQ
    exact cap_value_of_finite (u x) (hu.1 x hxQ) hx k
  have hsym : ∀ (k : ℝ) (hk : 0 < k) {H : (Fin n → ℝ) → (Fin n → ℝ)},
      MemSobolevLoc Q p hp1.le (fun x => (min (u x) (k : EReal)).toReal) H →
      MemSobolevLoc Q p hp1.le (fun x => trunc k hk (u x).toReal)
        (fun x => if |(min (u x) (k : EReal)).toReal| < k then H x else 0) := by
    intro k hk H hH
    refine Testing.KT3_memSobolevLoc_congr_fun (trunc_locJet hp1.le k hk hH) ?_
    filter_upwards [hcval k] with x hx
    simp only [hx, trunc, min_assoc, min_self]
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨H, hH, _⟩ := hcaps k
    exact ⟨_, hsym k hk hH⟩
  have hweighted := weighted_cap_energy Q p hp hpn ν Λ b hb u hu G hG hGpm hcval hsym
  refine ⟨hweighted, ?_⟩
  intro K hK hKQ
  obtain ⟨ζ, hζ, hζc, hζQ, hζrange, U, _, hKU, _, hζone⟩ :=
    exists_smooth_cutoff_eq_one Q.isOpen hK hKQ
  obtain ⟨c, hc, hζbound⟩ := hweighted ζ hζ hζc hζQ (fun x => (hζrange x).1)
  refine ⟨c / ν, div_nonneg hc hν.le, ?_⟩
  intro k hk hk1 J hJ
  obtain ⟨H, hH, -⟩ := hcaps k
  obtain ⟨hInt, _, _, h1, h2, h3⟩ := hζbound k hk1 H J hH hJ
  have hI : (∫ x in K, len (J x) ^ p) ≤ ∫ x in (Q : Set (Fin n → ℝ)), ζ x * len (J x) ^ p := by
    have he : (∫ x in K, len (J x) ^ p) = ∫ x in K, ζ x * len (J x) ^ p := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [hζone x (hKU hx), one_mul]
    rw [he]
    exact integral_mono_measure (Measure.restrict_mono hKQ le_rfl)
      (ae_of_all _ fun x => mul_nonneg (hζrange x).1 (Real.rpow_nonneg (len_nonneg _) _)) hInt
  rw [div_mul_eq_mul_div, le_div_iff₀ hν, mul_comm _ ν]
  exact (mul_le_mul_of_nonneg_left hI hν.le).trans (h1.trans (h2.trans h3))

end PLaplace.Paper
