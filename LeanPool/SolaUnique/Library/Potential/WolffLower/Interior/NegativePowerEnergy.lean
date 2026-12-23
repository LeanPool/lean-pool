/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Common.Potential.LevelEnergy
public import LeanPool.SolaUnique.Library.Sobolev.Product.Local

/-!
# Negative-power energy estimates

A cutoff times a negative power is an admissible test. The resulting
Caccioppoli estimate is used to bound the gradient of a supersolution.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open scoped ContDiff Pointwise

/-- A scaled Young inequality: for `p > 1`, `L > 0`, `h ≥ 0`, `w > 0` and any `e`,
`h^{p-1} ≤ L^{p/(p-1)} h^p w^{-e p/(p-1)} + L^{-p} w^{e p}`. -/
theorem WI2_young_split {p e L h w : ℝ} (hp : 1 < p) (hL : 0 < L) (hh : 0 ≤ h) (hw : 0 < w) :
    h ^ (p - 1) ≤ L ^ (p / (p - 1)) * (h ^ p * w ^ (-(e * (p / (p - 1))))) +
      (L ^ p)⁻¹ * w ^ (e * p) := by
  have hp1 : 0 < p - 1 := by linarith
  have hP : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have hP1 : 1 ≤ p / (p - 1) := by rw [le_div_iff₀ hp1]; linarith
  have hA0 : 0 ≤ h ^ (p - 1) * w ^ (-e) * L := by positivity
  have hB0 : 0 ≤ w ^ e * L⁻¹ := by positivity
  have hAB : h ^ (p - 1) * w ^ (-e) * L * (w ^ e * L⁻¹) = h ^ (p - 1) := by
    rw [Real.rpow_neg hw.le]
    have hwe : w ^ e ≠ 0 := (Real.rpow_pos_of_pos hw e).ne'
    field_simp
  have hY := Real.young_inequality_of_nonneg hA0 hB0 hP
  have hAP : (h ^ (p - 1) * w ^ (-e) * L) ^ (p / (p - 1)) =
      L ^ (p / (p - 1)) * (h ^ p * w ^ (-(e * (p / (p - 1))))) := by
    rw [Real.mul_rpow (by positivity) hL.le, Real.mul_rpow (Real.rpow_nonneg hh _)
      (Real.rpow_nonneg hw.le _), ← Real.rpow_mul hh, ← Real.rpow_mul hw.le,
      show (p - 1) * (p / (p - 1)) = p by field_simp, show -e * (p / (p - 1)) = -(e * (p / (p - 1)))
        by ring]
    ring
  have hBp : (w ^ e * L⁻¹) ^ p = (L ^ p)⁻¹ * w ^ (e * p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hw.le _) (inv_nonneg.2 hL.le), ← Real.rpow_mul hw.le,
      Real.inv_rpow hL.le]
    ring
  calc h ^ (p - 1) = h ^ (p - 1) * w ^ (-e) * L * (w ^ e * L⁻¹) := hAB.symm
    _ ≤ (h ^ (p - 1) * w ^ (-e) * L) ^ (p / (p - 1)) / (p / (p - 1)) +
          (w ^ e * L⁻¹) ^ p / p := hY
    _ ≤ (h ^ (p - 1) * w ^ (-e) * L) ^ (p / (p - 1)) + (w ^ e * L⁻¹) ^ p :=
        add_le_add (div_le_self (Real.rpow_nonneg hA0 _) hP1)
          (div_le_self (Real.rpow_nonneg hB0 _) hp.le)
    _ = _ := by rw [hAP, hBp]

section PowerTesting

open Metric _root_.PLaplace.Positive
open scoped Convolution ENNReal NNReal

/-- Caccioppoli inequality for the powers `V^{-(p+q)}`, `1 - p < q` (`Z4_cacc` with `0 < q`
relaxed to `1 - p < q`, i.e. any test exponent `a = p - 1 + q > 0`, and with the integrability of
the left side on `Q` added): with `V = max v (-δ/2) + δ`,
`∫_Q η^p |G|^p V^{-(p+q)} ≤ (2 p κ s^(1-p) / a) ∫_Q V^{-q} |∇η|^p`. -/
theorem WI2_Z4_cacc {n : ℕ} {p κ q s : ℝ} (hp1 : 1 < p) (hκ0 : 0 < κ) (hq : 1 - p < q)
    (hs0 : 0 < s) (hps : p * κ * s = (p - 1 + q) / 2) {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hstruct : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ κ * ν * len ξ ^ (p - 1))
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hsup : IsSupersolution Q p b v G)
    (hv0 : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), 0 ≤ v y) {δ : ℝ} (hδ : 0 < δ)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ))) (hη0 : ∀ x, 0 ≤ η x) :
    Integrable (fun x => η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q))))
        (volume.restrict (Q : Set (Fin n → ℝ))) ∧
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
  -- the weight `V^{-q}` is integrable on the patch: bounded when `q ≥ 0`, and at most
  -- `1 + V^p` with `V ∈ Lᵖ` when `1 - p < q < 0`
  have hfinW : IsFiniteMeasure (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have hVL : MemLp (fun x => max (v x) (-(δ / 2)) + δ) (ENNReal.ofReal p)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    refine ((hvG.1 W hVc hVQ).norm.add (memLp_const (3 * δ / 2))).mono'
      hVfm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (PLaplace.clipped_add_pos hδ (v x)).le]
    change max (v x) (-(δ / 2)) + δ ≤ ‖v x‖ + 3 * δ / 2
    rw [Real.norm_eq_abs]
    have h1 : max (v x) (-(δ / 2)) ≤ |v x| + δ / 2 :=
      max_le ((le_abs_self _).trans (by linarith)) (by linarith [abs_nonneg (v x)])
    linarith
  have hVp : Integrable (fun x => (max (v x) (-(δ / 2)) + δ) ^ p)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    have h := hVL.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by linarith)).ne'
      ENNReal.ofReal_ne_top
    refine h.congr (ae_of_all _ fun x => ?_)
    change ‖max (v x) (-(δ / 2)) + δ‖ ^ (ENNReal.ofReal p).toReal =
      (max (v x) (-(δ / 2)) + δ) ^ p
    rw [ENNReal.toReal_ofReal (by linarith), Real.norm_of_nonneg (PLaplace.clipped_add_pos hδ (v
        x)).le]
  have hVq : Integrable (fun x => (max (v x) (-(δ / 2)) + δ) ^ (-q))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    refine ((integrable_const ((δ / 2) ^ (-q) + 1)).add hVp).mono'
      (hVfm.pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have ht := PLaplace.clipped_add_pos hδ (v x)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    have h1 : 0 ≤ (δ / 2) ^ (-q) := by positivity
    have h2 : 0 ≤ (max (v x) (-(δ / 2)) + δ) ^ p := Real.rpow_nonneg ht.le _
    change (max (v x) (-(δ / 2)) + δ) ^ (-q) ≤ (δ / 2) ^ (-q) + 1 + (max (v x) (-(δ / 2)) + δ) ^ p
    rcases le_or_gt (-q) 0 with hq0 | hq0
    · have h3 := PLaplace.clipped_add_rpow_le hq0 hδ (v x)
      linarith
    · rcases le_or_gt (max (v x) (-(δ / 2)) + δ) 1 with ht1 | ht1
      · have h3 := Real.rpow_le_one ht.le ht1 hq0.le
        linarith
      · have h3 := Real.rpow_le_rpow_of_exponent_le ht1.le (show -q ≤ p by linarith)
        linarith
  obtain ⟨Cb, hCb⟩ := hB_cont.bounded_above_of_compact_support hB_supp
  have hB_int : Integrable (fun x => (max (v x) (-(δ / 2)) + δ) ^ (-q) *
      len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    hVq.mul_bdd hB_cont.aestronglyMeasurable (ae_of_all _ hCb)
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
  refine ⟨IntegrableOn.of_forall_sdiff_eq_zero he_int Q.isOpen.measurableSet fun x hx => ?_, ?_⟩
  · change η x ^ p * _ = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKT h), Real.zero_rpow hp0, zero_mul]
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

end PowerTesting

/-- **Caccioppoli inequality for a small negative power.**
For `p > 1`, `κ > 0` and `a > 0` there is `C > 0` such that for every field with coercivity
`ν > 0` and growth `κν` on `Q`, every open `V ⊆ Q`, every weak supersolution `(v, H)` in `V` with
`v ≥ 0` a.e. there, every `δ > 0` and every nonnegative smooth `η` with compact support in `V`:
`η^p |H|^p (v + δ)^{-(1+a)}` is integrable on `V` and
`∫_V η^p |H|^p (v + δ)^{-(1+a)} ≤ C ∫_V (v + δ)^{p-1-a} |Dη|^p`, with
`C = 2pκ s^{1-p} / a`, `s = a / (2pκ)`. The supersolution is tested with `η^p (v + δ)^{-a}`
using `PLaplace.WI2_Z4_cacc`; a.e. on `V`, `max v (-δ/2) + δ = v + δ`. -/
theorem WI2_cacc_neg (n : ℕ) (p κ a : ℝ) (hp : 1 < p) (hκ : 0 < κ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      Positive.StructureOn Q p ν (κ * ν) b →
      ∀ (V : TopologicalSpace.Opens (Fin n → ℝ)), V ≤ Q →
      ∀ (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        Positive.IsSupersolution V p b v H →
        (∀ᵐ y ∂(volume.restrict (V : Set (Fin n → ℝ))), 0 ≤ v y) →
      ∀ δ : ℝ, 0 < δ → ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (V : Set (Fin n → ℝ)) → (∀ y, 0 ≤ η y) →
        Integrable (fun y => η y ^ p * (len (H y) ^ p * (v y + δ) ^ (-(1 + a))))
            (volume.restrict (V : Set (Fin n → ℝ))) ∧
        ∫ y in (V : Set (Fin n → ℝ)), η y ^ p * (len (H y) ^ p * (v y + δ) ^ (-(1 + a))) ≤
          C * ∫ y in (V : Set (Fin n → ℝ)),
            (v y + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p := by
  have hs0 : 0 < a / (2 * p * κ) := by positivity
  refine ⟨2 * p * κ * (a / (2 * p * κ)) ^ (1 - p) / a, by positivity, ?_⟩
  intro Q b ν hν hb V hVQ v H hv hv0 δ hδ η hη hηc hηV hη0
  have hstruct : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ κ * ν * len ξ ^ (p - 1) :=
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVQ) hb.2.2
  have hps : p * κ * (a / (2 * p * κ)) = (p - 1 + (a - (p - 1))) / 2 := by
    field_simp
    ring
  obtain ⟨hI, hJ⟩ := WI2_Z4_cacc (q := a - (p - 1)) hp hκ (by linarith) hs0 hps hν hstruct hv
    hv0 hδ hη hηc hηV hη0
  have e1 : p - 1 + (a - (p - 1)) = a := by ring
  have e2 : -(p + (a - (p - 1))) = -(1 + a) := by ring
  have e3 : -(a - (p - 1)) = p - 1 - a := by ring
  rw [e2] at hI
  rw [e1, e2, e3] at hJ
  have hmax : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))),
      max (v x) (-(δ / 2)) + δ = v x + δ :=
    hv0.mono fun x hx => by rw [max_eq_left (by linarith)]
  refine ⟨hI.congr (hmax.mono fun x hx => by simp only [hx]), ?_⟩
  calc ∫ y in (V : Set (Fin n → ℝ)), η y ^ p * (len (H y) ^ p * (v y + δ) ^ (-(1 + a)))
      = ∫ y in (V : Set (Fin n → ℝ)),
          η y ^ p * (len (H y) ^ p * (max (v y) (-(δ / 2)) + δ) ^ (-(1 + a))) :=
        integral_congr_ae (hmax.mono fun x hx => by simp only [hx])
    _ ≤ 2 * p * κ * (a / (2 * p * κ)) ^ (1 - p) / a * ∫ y in (V : Set (Fin n → ℝ)),
          (max (v y) (-(δ / 2)) + δ) ^ (p - 1 - a) *
            len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p := hJ
    _ = 2 * p * κ * (a / (2 * p * κ)) ^ (1 - p) / a * ∫ y in (V : Set (Fin n → ℝ)),
          (v y + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p := by
        congr 1
        exact integral_congr_ae (hmax.mono fun x hx => by simp only [hx])

end PLaplace

end
