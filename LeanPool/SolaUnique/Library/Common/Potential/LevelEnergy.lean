/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct

/-!
# Upper-level, negative-power, and oscillation estimates
-/

public section

open MeasureTheory Filter Topology Metric PLaplace.Positive
open scoped ContDiff Convolution ENNReal NNReal

namespace PLaplace

/-- The upper-level Caccioppoli inequality bounds interior gradient energy by a weighted upper
truncation. -/
theorem upperLevel_energy_le (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), IsSubsolution Q p b v G →
      ∀ (k : ℝ) (η : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ η x) →
        (∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * len (if k < v x then G x else 0) ^ p) ≤
          A * ∫ x in (Q : Set (Fin n → ℝ)),
            max (v x - k) 0 ^ p * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
  obtain ⟨hp2, -⟩ := hp
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hκ0 : 0 < κ := by linarith
  have hM : 0 < 2 * p * κ := by positivity
  refine ⟨2 * (p * κ * (2 * p * κ) ^ (p - 1)), by positivity, ?_⟩
  intro Q b ν hν hS v G hsub k η hη hηc hηQ hη0
  obtain ⟨-, ⟨hbm, hbc⟩, hbs⟩ := hS
  obtain ⟨hpv, hvjet, htest⟩ := hsub
  obtain ⟨hwL, hHL, hwH⟩ := PLaplace.posPart_locJet hpv hvjet k
  have hK : IsCompact (tsupport η) := hηc.isCompact
  have hKm : MeasurableSet (tsupport η) := hK.measurableSet
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1.le
  set w : (Fin n → ℝ) → ℝ := fun x => max (v x - k) 0 with hw
  set H : (Fin n → ℝ) → (Fin n → ℝ) := fun x => if k < v x then G x else 0 with hH
  set Dη : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ η x (Pi.single i 1) with hDη
  set θ : (Fin n → ℝ) → ℝ := fun x => η x ^ p with hθ
  change ∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * len (H x) ^ p ≤
    2 * (p * κ * (2 * p * κ) ^ (p - 1)) *
      ∫ x in (Q : Set (Fin n → ℝ)), w x ^ p * len (Dη x) ^ p
  have hθx : ∀ x, θ x = η x ^ p := fun x => rfl
  have hw0 : ∀ x, 0 ≤ w x := fun x => le_max_right _ _
  -- the cutoff `θ = η^p` is `C¹` with compact support in `Q`
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hθ1 : ContDiff ℝ 1 θ := by
    have h := (hη.of_le (by simp) : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) η).rpow_const_of_le
      (p := p) (by exact_mod_cast hp1.le)
    simpa using h
  have hθ0 : ∀ x, 0 ≤ θ x := fun x => Real.rpow_nonneg (hη0 x) p
  have hθK : ∀ x, x ∉ tsupport η → θ x = 0 := fun x hx => by
    rw [hθx, image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp0.ne']
  have hθs : tsupport θ ⊆ tsupport η :=
    closure_minimal (fun x hx => subset_tsupport η fun h => hx (by
      rw [hθx, h, Real.zero_rpow hp0.ne'])) (isClosed_tsupport _)
  have hθc : HasCompactSupport θ := hK.of_isClosed_subset (isClosed_tsupport _) hθs
  have hθQ : tsupport θ ⊆ (Q : Set (Fin n → ℝ)) := hθs.trans hηQ
  have hDθ : ∀ x, (fun i => fderiv ℝ θ x (Pi.single i 1)) = (p * η x ^ (p - 1)) • Dη x := by
    intro x
    have h1 : HasFDerivAt θ ((p * η x ^ (p - 1)) • fderiv ℝ η x) x :=
      (hη1.differentiable (by simp) x).hasFDerivAt.rpow_const (Or.inr hp1.le)
    funext i
    rw [h1.fderiv]
    simp [hDη]
  have hDηc : Continuous Dη :=
    continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDηK : ∀ x, x ∉ tsupport η → Dη x = 0 := fun x hx => by
    have : x ∉ tsupport (fderiv ℝ η) := fun h => hx (tsupport_fderiv_subset ℝ h)
    funext i
    simp [hDη, image_eq_zero_of_notMem_tsupport this]
  have hDθv : Continuous fun x => (fun i => fderiv ℝ θ x (Pi.single i 1)) :=
    continuous_pi fun i => (hθ1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDθK : ∀ x, x ∉ tsupport η → (fun i => fderiv ℝ θ x (Pi.single i 1)) = 0 :=
    fun x hx => by rw [hDθ x, hDηK x hx, smul_zero]
  obtain ⟨Mθ, hMθ⟩ := hθ1.continuous.bounded_above_of_compact_support hθc
  obtain ⟨MD, hMD⟩ := hDθv.bounded_above_of_compact_support (HasCompactSupport.intro hK hDθK)
  -- the test `θ (v - k)₊` and its weak gradient
  have hwloc : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) →
      IntegrableOn w L := fun L hL hLQ => PLaplace.integrableOn_of_isCompact hwL hL hLQ
  have hHloc : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) →
      IntegrableOn H L := fun L hL hLQ => PLaplace.integrableOn_of_isCompact hHL hL hLQ
  have hprod := PLaplace.hasWeakGradient_contDiffOne_mul hwloc hHloc hwH hθ1 hθc hθQ
  set Ψ : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x => θ x • H x + w x • (fun i => fderiv ℝ θ x (Pi.single i 1)) with hΨ
  have hprod' : HasWeakGradient Q (fun x => θ x * w x) Ψ := by
    have hΨeq : (fun x i => θ x * H x i + w x * fderiv ℝ θ x (Pi.single i 1)) = Ψ := by
      funext x i
      simp [hΨ]
    rw [← hΨeq]
    exact hprod
  have hwK : MemLp w (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    PLaplace.memLp_of_isCompact hwL hK hηQ
  have hHK : MemLp H (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    PLaplace.memLp_of_isCompact hHL hK hηQ
  have hΨK : ∀ x, x ∉ tsupport η → Ψ x = 0 := fun x hx => by
    simp only [hΨ]
    rw [hθK x hx, hDθK x hx]
    simp
  have hΨKm : MemLp Ψ (ENNReal.ofReal p) (volume.restrict (tsupport η)) := by
    refine ((hHK.norm.const_mul Mθ).add (hwK.norm.const_mul MD)).mono'
      ((hθ1.continuous.aestronglyMeasurable.smul hHK.aestronglyMeasurable).add
        (hwK.aestronglyMeasurable.smul hDθv.aestronglyMeasurable))
      (Eventually.of_forall fun x => ?_)
    calc ‖Ψ x‖ ≤ ‖θ x • H x‖ + ‖w x • (fun i => fderiv ℝ θ x (Pi.single i 1))‖ :=
          norm_add_le _ _
      _ = ‖θ x‖ * ‖H x‖ + ‖w x‖ * ‖(fun i => fderiv ℝ θ x (Pi.single i 1))‖ := by
          rw [norm_smul, norm_smul]
      _ ≤ Mθ * ‖H x‖ + ‖w x‖ * MD := by
          gcongr
          · exact hMθ x
          · exact hMD x
      _ = Mθ * ‖H x‖ + MD * ‖w x‖ := by ring
  have hΨLp : MemLp Ψ (ENNReal.ofReal p) volume := by
    have e : (tsupport η).indicator Ψ = Ψ := Set.indicator_eq_self.2 fun x hx => by
      by_contra h
      exact hx (hΨK x h)
    rw [← e]
    exact (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 hΨKm
  have hψK : ∀ x, x ∉ tsupport η → θ x * w x = 0 := fun x hx => by rw [hθK x hx, zero_mul]
  have hψloc : LocallyIntegrable (fun x => θ x * w x) volume := by
    have hψKm : MemLp (fun x => θ x * w x) (ENNReal.ofReal p) (volume.restrict (tsupport η)) := by
      refine (hwK.norm.const_mul Mθ).mono'
        (hθ1.continuous.aestronglyMeasurable.mul hwK.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hMθ x) (norm_nonneg _)
    have e : (tsupport η).indicator (fun x => θ x * w x) = fun x => θ x * w x :=
      Set.indicator_eq_self.2 fun x hx => by
        by_contra h
        exact hx (hψK x h)
    rw [← e]
    exact ((memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 hψKm).locallyIntegrable hp1'
  -- the flux is in `L^{p'}` on compact subsets of `Q`
  have hBq : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) →
      MemLp (fun x => b x (G x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict L) :=
    fun L hL hLQ => memLp_flux_on_compact ⟨hp1, ⟨hbm, hbc⟩, hbs⟩
      (mul_nonneg hκ0.le hν.le) hvjet.2.1 hL hLQ
  -- the weak sign against the test
  obtain ⟨hIdot, hdot⟩ := PLaplace.integral_dot_nonpos_of_jet (Q := Q) (B := fun x => b x (G x))
    (ψ := fun x => θ x * w x) (Ψ := Ψ) hp1 htest hBq hK hηQ
    (fun x => mul_nonneg (hθ0 x) (hw0 x)) hψK hΨK hψloc hΨLp hprod'
  -- integrability of both sides
  have hXK : IntegrableOn (fun x => η x ^ p * len (H x) ^ p) (tsupport η) := by
    have h1 := (PLaplace.memLp_len hHK).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top
    have h2 : IntegrableOn (fun x => η x ^ p * ‖len (H x)‖ ^ (ENNReal.ofReal p).toReal)
        (tsupport η) :=
      IntegrableOn.continuousOn_mul (g := fun x => η x ^ p) hθ1.continuous.continuousOn h1 hK
    refine h2.congr_fun (fun x _ => ?_) hKm
    dsimp only
    rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (PLaplace.len_nonneg _)]
  have hYK : IntegrableOn (fun x => w x ^ p * len (Dη x) ^ p) (tsupport η) := by
    have h1 := hwK.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    have hc : Continuous fun x => len (Dη x) ^ p :=
      (PLaplace.continuous_len.comp hDηc).rpow_const fun _ => Or.inr hp0.le
    have h2 : IntegrableOn (fun x => ‖w x‖ ^ (ENNReal.ofReal p).toReal * len (Dη x) ^ p)
        (tsupport η) :=
      IntegrableOn.mul_continuousOn h1 hc.continuousOn hK
    refine h2.congr_fun (fun x _ => ?_) hKm
    dsimp only
    rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hw0 x)]
  have hXQ : Integrable (fun x => η x ^ p * len (H x) ^ p)
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    hXK.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx.2, Real.zero_rpow hp0.ne', zero_mul]
  have hYQ : Integrable (fun x => w x ^ p * len (Dη x) ^ p)
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    hYK.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => by
      rw [hDηK x hx.2, PLaplace.len_zero, Real.zero_rpow hp0.ne', mul_zero]
  -- the pointwise inequality: coercivity, growth, Cauchy–Schwarz and Young
  have h2pk : p * κ / (2 * p * κ) = 1 / 2 := by
    field_simp
  have hpt : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))),
      ν * (η x ^ p * len (H x) ^ p) ≤
        2 * dot (b x (G x)) (Ψ x) +
          2 * (ν * (p * κ * (2 * p * κ) ^ (p - 1))) * (w x ^ p * len (Dη x) ^ p) := by
    filter_upwards [hbs] with x hx
    have hΨx : dot (b x (G x)) (Ψ x) = η x ^ p * dot (b x (G x)) (H x) +
        w x * (p * η x ^ (p - 1)) * dot (b x (G x)) (Dη x) := by
      simp only [hΨ]
      rw [PLaplace.dot_add_smul, hDθ x, PLaplace.dot_smul, hθx]
      ring
    by_cases hkv : k < v x
    · have hHx : H x = G x := ite_eq_left hkv
      rw [hHx] at hΨx ⊢
      have ha : 0 ≤ η x * len (G x) := mul_nonneg (hη0 x) (PLaplace.len_nonneg _)
      have hy : 0 ≤ w x * len (Dη x) := mul_nonneg (hw0 x) (PLaplace.len_nonneg _)
      have hY := PLaplace.young_div hp1 ha hy hM
      rw [Real.mul_rpow (hη0 x) (PLaplace.len_nonneg _), Real.mul_rpow (hη0 x)
          (PLaplace.len_nonneg _),
        Real.mul_rpow (hw0 x) (PLaplace.len_nonneg _)] at hY
      have hco := (hx (G x)).1
      have hgr := (hx (G x)).2
      have hcs : -dot (b x (G x)) (Dη x) ≤ len (b x (G x)) * len (Dη x) :=
        (neg_le_abs _).trans (PLaplace.abs_dot_le _ _)
      have t1 : η x ^ p * (ν * len (G x) ^ p) ≤ η x ^ p * dot (b x (G x)) (G x) :=
        mul_le_mul_of_nonneg_left hco (Real.rpow_nonneg (hη0 x) _)
      have hwp : 0 ≤ w x * (p * η x ^ (p - 1)) :=
        mul_nonneg (hw0 x) (mul_nonneg hp0.le (Real.rpow_nonneg (hη0 x) _))
      have t2 : w x * (p * η x ^ (p - 1)) * (-dot (b x (G x)) (Dη x)) ≤
          w x * (p * η x ^ (p - 1)) * (κ * ν * len (G x) ^ (p - 1) * len (Dη x)) :=
        mul_le_mul_of_nonneg_left (hcs.trans
          (mul_le_mul_of_nonneg_right hgr (PLaplace.len_nonneg _))) hwp
      have t3 := mul_le_mul_of_nonneg_left hY (mul_pos hν (mul_pos hp0 hκ0)).le
      have key : ν * (p * κ) * (η x ^ p * len (G x) ^ p / (2 * p * κ)) =
          ν * (η x ^ p * len (G x) ^ p) / 2 := by
        rw [show ν * (p * κ) * (η x ^ p * len (G x) ^ p / (2 * p * κ)) =
          ν * (η x ^ p * len (G x) ^ p) * (p * κ / (2 * p * κ)) by ring, h2pk]
        ring
      nlinarith [t1, t2, t3, key, hΨx]
    · have hHx : H x = 0 := ite_eq_right hkv
      have hwx : w x = 0 := max_eq_right (by linarith [not_lt.1 hkv])
      rw [hΨx, hHx, hwx, PLaplace.len_zero, PLaplace.dot_zero, Real.zero_rpow hp0.ne']
      simp
  -- integrate
  have hg : Integrable (fun x => 2 * dot (b x (G x)) (Ψ x) +
      2 * (ν * (p * κ * (2 * p * κ) ^ (p - 1))) * (w x ^ p * len (Dη x) ^ p))
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    (hIdot.const_mul 2).add (hYQ.const_mul _)
  have hint := integral_mono_ae (hXQ.const_mul ν) hg hpt
  rw [integral_const_mul, integral_add (hIdot.const_mul 2) (hYQ.const_mul _),
    integral_const_mul, integral_const_mul] at hint
  have h2 : ν * ∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * len (H x) ^ p ≤
      ν * (2 * (p * κ * (2 * p * κ) ^ (p - 1)) *
        ∫ x in (Q : Set (Fin n → ℝ)), w x ^ p * len (Dη x) ^ p) := by
    nlinarith [hint, hdot]
  exact le_of_mul_le_mul_left h2 hν

/-- The absolute difference of an average and a constant is bounded by the average absolute
deviation from that constant. -/
theorem abs_average_sub_le {n : ℕ} {s : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IntegrableOn f s) (hs : volume s ≠ ⊤) (hs0 : volume s ≠ 0) (c : ℝ) :
    |(⨍ y in s, f y) - c| ≤ ⨍ y in s, |f y - c| := by
  have hv : 0 < volume.real s := ENNReal.toReal_pos hs0 hs
  have hint : ∫ y in s, (f y - c) = (∫ y in s, f y) - volume.real s * c := by
    rw [integral_sub hf (integrableOn_const hs), setIntegral_const, smul_eq_mul]
  have habs : |∫ y in s, (f y - c)| ≤ ∫ y in s, |f y - c| := abs_integral_le_integral_abs
  rw [hint] at habs
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have e : (volume.real s)⁻¹ * (∫ y in s, f y) - c =
      (volume.real s)⁻¹ * ((∫ y in s, f y) - volume.real s * c) := by
    rw [mul_sub, inv_mul_cancel_left₀ hv.ne']
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hv)]
  exact mul_le_mul_of_nonneg_left habs (inv_nonneg.2 hv.le)

/-- The real value of an extended-real truncation coerces back to the same truncation when it has a
finite lower bound. -/
theorem coe_toReal_min_eq {a : EReal} {m K : ℝ} (ha : (m : EReal) ≤ a) (hmK : m ≤ K) :
    (((min a (K : EReal)).toReal : ℝ) : EReal) = min a (K : EReal) := by
  refine EReal.coe_toReal ?_ ?_
  · exact ((min_le_right _ _).trans_lt (EReal.coe_lt_top K)).ne
  · exact ((EReal.bot_lt_coe m).trans_le (le_min ha (EReal.coe_le_coe_iff.2 hmK))).ne'

/-- The negative-power test gives the pointwise coercivity and error inequality. -/
theorem negativePower_pointwise_energy_le {p a s N η U L D : ℝ} (hp1 : 1 < p) (hpN : p ≤ N) (hη0
    : 0 ≤ η)
    (hη1 : η ≤ 1) (hU : 0 < U) (hL : 0 ≤ L) (hD : 0 ≤ D) (hs : 0 < s) :
    η ^ (N - 1) * U ^ (-a) * (L ^ (p - 1) * D) ≤
      s * (η ^ N * (U ^ (-a - 1) * L ^ p)) + s ^ (1 - p) * (U ^ (p - 1 - a) * D ^ p) := by
  have hp0 : p ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
  have hu1 : 0 ≤ U ^ (-(a + 1) / p) := Real.rpow_nonneg hU.le _
  have hu2 : 0 ≤ U ^ ((p - 1 - a) / p) := Real.rpow_nonneg hU.le _
  have he : 0 ≤ η ^ (N / p) := Real.rpow_nonneg hη0 _
  have hA0 : 0 ≤ η ^ (N / p) * (U ^ (-(a + 1) / p) * L) := mul_nonneg he (mul_nonneg hu1 hL)
  have hB0 : 0 ≤ U ^ ((p - 1 - a) / p) * D := mul_nonneg hu2 hD
  have hNp : 1 ≤ N / p := (one_le_div (by linarith)).2 hpN
  have hmono : η ^ (N - 1) ≤ η ^ (N / p * (p - 1)) := by
    refine Real.rpow_le_rpow_of_exponent_ge' hη0 hη1
      (mul_nonneg (by linarith) (by linarith)) ?_
    rw [mul_sub, mul_one, div_mul_cancel₀ N hp0]
    linarith
  have eAB : η ^ (N / p * (p - 1)) * U ^ (-a) * (L ^ (p - 1) * D) =
      (η ^ (N / p) * (U ^ (-(a + 1) / p) * L)) ^ (p - 1) * (U ^ ((p - 1 - a) / p) * D) := by
    rw [Real.mul_rpow he (mul_nonneg hu1 hL), Real.mul_rpow hu1 hL, ← Real.rpow_mul hη0,
      ← Real.rpow_mul hU.le]
    have e : U ^ (-a) = U ^ (-(a + 1) / p * (p - 1)) * U ^ ((p - 1 - a) / p) := by
      rw [← Real.rpow_add hU]
      congr 1
      field_simp
      ring
    rw [e]
    ring
  have eA : (η ^ (N / p) * (U ^ (-(a + 1) / p) * L)) ^ p = η ^ N * (U ^ (-a - 1) * L ^ p) := by
    rw [Real.mul_rpow he (mul_nonneg hu1 hL), Real.mul_rpow hu1 hL, ← Real.rpow_mul hη0,
      ← Real.rpow_mul hU.le, div_mul_cancel₀ _ hp0, div_mul_cancel₀ _ hp0, neg_add']
  have eB : (U ^ ((p - 1 - a) / p) * D) ^ p = U ^ (p - 1 - a) * D ^ p := by
    rw [Real.mul_rpow hu2 hD, ← Real.rpow_mul hU.le, div_mul_cancel₀ _ hp0]
  have hR : 0 ≤ U ^ (-a) * (L ^ (p - 1) * D) :=
    mul_nonneg (Real.rpow_nonneg hU.le _) (mul_nonneg (Real.rpow_nonneg hL _) hD)
  calc η ^ (N - 1) * U ^ (-a) * (L ^ (p - 1) * D)
      ≤ η ^ (N / p * (p - 1)) * U ^ (-a) * (L ^ (p - 1) * D) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hmono hR
    _ = (η ^ (N / p) * (U ^ (-(a + 1) / p) * L)) ^ (p - 1) * (U ^ ((p - 1 - a) / p) * D) := eAB
    _ ≤ s * (η ^ (N / p) * (U ^ (-(a + 1) / p) * L)) ^ p +
          s ^ (1 - p) * (U ^ ((p - 1 - a) / p) * D) ^ p := PLaplace.young_mul_rpow hp1 hs hA0 hB0
    _ = _ := by rw [eA, eB]

/-- The supersolution sign holds on the cutoff times shifted clipped power of the solution. -/
theorem integral_dot_signedPower_nonneg {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp : 1 < p)
    {β : (Fin n → ℝ) → (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} {Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) {d : ℝ} (hd : 0 < d)
    (hdQ : thickening d K ⊆ (Q : Set (Fin n → ℝ)))
    (hφ0 : ∀ x, 0 ≤ φ x) (hφK : ∀ x, x ∉ K → φ x = 0) (hΦK : ∀ x, x ∉ K → Φ x = 0)
    (hW : HasWeakGradient Q φ Φ) (hφloc : LocallyIntegrable φ volume)
    (hΦ : MemLp Φ (ENNReal.ofReal p) volume)
    {g : (Fin n → ℝ) → ℝ} (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) volume)
    (hβ : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), x ∈ thickening d K → len (β x) ≤ g x)
    (hsign : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ ψ x) →
      Integrable (fun x => dot (β x) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
          (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        0 ≤ ∫ x in (Q : Set (Fin n → ℝ)), dot (β x) (fun i => fderiv ℝ ψ x (Pi.single i 1))) :
    Integrable (fun x => dot (β x) (Φ x)) (volume.restrict (Q : Set (Fin n → ℝ))) ∧
      0 ≤ ∫ x in (Q : Set (Fin n → ℝ)), dot (β x) (Φ x) := by
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hPtop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hP0 : ENNReal.ofReal p ≠ 0 := (lt_of_lt_of_le zero_lt_one hP1).ne'
  have hconj : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  have hKd : K ⊆ thickening d K := self_subset_thickening hd K
  have hφQ : ∀ y, y ∉ (Q : Set (Fin n → ℝ)) → φ y = 0 :=
    fun y hy => hφK y fun h => hy (hdQ (hKd h))
  have hΦQ : ∀ y, y ∉ (Q : Set (Fin n → ℝ)) → Φ y = 0 :=
    fun y hy => hΦK y fun h => hy (hdQ (hKd h))
  have hΦloc : LocallyIntegrable Φ volume := hΦ.locallyIntegrable hP1
  have hε : ∀ k : ℕ, 0 < d / ((k : ℝ) + 3) := fun k => by positivity
  have hεd : ∀ k : ℕ, d / ((k : ℝ) + 3) < d / 2 := by
    intro k
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  let ρ : ℕ → ContDiffBump (0 : Fin n → ℝ) := fun k =>
    ⟨d / ((k : ℝ) + 3) / 2, d / ((k : ℝ) + 3), half_pos (hε k), half_lt_self (hε k)⟩
  have hρr : ∀ k, (ρ k).rOut = d / ((k : ℝ) + 3) := fun k => rfl
  have hρ : Tendsto (fun k => (ρ k).rOut) atTop (𝓝 0) := by
    simp only [hρr]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hρd : ∀ k, thickening (ρ k).rOut K ⊆ thickening d K := fun k =>
    thickening_mono (by rw [hρr]; linarith [hεd k]) K
  have hk : ∀ k, Integrable (fun x => dot (β x)
        (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) x))
        (volume.restrict (Q : Set (Fin n → ℝ))) ∧
      0 ≤ ∫ x in (Q : Set (Fin n → ℝ)), dot (β x)
        (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) x) := by
    intro k
    have hm : ContDiff ℝ ∞ ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) :=
      (ρ k).hasCompactSupport_normed.contDiff_convolution_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).contDiff_normed (n := ⊤)) hφloc
    have hsupp : tsupport ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) ⊆
        cthickening (ρ k).rOut K := by
      refine closure_minimal (fun x hx => ?_) isClosed_cthickening
      by_contra h
      exact hx (mollify_eq_zero (ρ k) K φ hφK
        (fun h' => h (thickening_subset_cthickening _ _ h')))
    have hcth : cthickening (ρ k).rOut K ⊆ thickening (d / 2) K :=
      cthickening_subset_thickening' (half_pos hd) (hεd k) K
    have hmc : HasCompactSupport
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) :=
      hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hsupp
    have hmQ : tsupport ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) ⊆
        (Q : Set (Fin n → ℝ)) :=
      hsupp.trans (hcth.trans ((thickening_mono (half_le_self hd.le) K).trans hdQ))
    have hm0 : ∀ x, 0 ≤ ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x := by
      intro x
      rw [convolution_def]
      refine integral_nonneg fun t => ?_
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact mul_nonneg ((ρ k).nonneg_normed t) (hφ0 _)
    have hgrad : ∀ x, (fun i => fderiv ℝ
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x (Pi.single i 1)) =
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) x := by
      intro x
      by_cases hx : x ∈ thickening (d / 2) K
      · funext i
        refine fderiv_mollify hW hφQ hΦQ hφloc hΦloc (ρ k) x ?_ i
        intro y hy
        obtain ⟨z, hzK, hxz⟩ := mem_thickening_iff.1 hx
        apply hdQ
        refine mem_thickening_iff.2 ⟨z, hzK, ?_⟩
        have hy' : dist y x ≤ d / ((k : ℝ) + 3) := mem_closedBall.1 hy
        have := hεd k
        calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
          _ < d := by linarith
      · have hx1 : x ∉ tsupport (fderiv ℝ
            ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ)) :=
          fun h => hx (hcth (hsupp (tsupport_fderiv_subset ℝ h)))
        have hx2 : x ∉ thickening (ρ k).rOut K :=
          fun h => hx (hcth (thickening_subset_cthickening _ _ h))
        rw [image_eq_zero_of_notMem_tsupport hx1, mollify_eq_zero (ρ k) K Φ hΦK hx2]
        funext i
        simp
    have e : (fun x => dot (β x) (fun i => fderiv ℝ
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x (Pi.single i 1))) =
        fun x => dot (β x)
          (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) x) :=
      funext fun x => congrArg (dot (β x)) (hgrad x)
    obtain ⟨h1, h2⟩ := hsign _ hm hmc hmQ hm0
    rw [e] at h1 h2
    exact ⟨h1, h2⟩
  have hNtend := tendsto_mollify hP1 hPtop hρ hΦ
  have hTM : TendstoInMeasure volume
      (fun k => (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) atTop Φ :=
    tendstoInMeasure_of_tendsto_eLpNorm hP0 hNtend
  obtain ⟨ns, -, hns⟩ := hTM.exists_seq_tendsto_ae
  have hfm : AEStronglyMeasurable (fun x => dot (β x) (Φ x))
      (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => (hk (ns i)).1.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae hns] with x hx
    exact ((PLaplace.continuous_dot_const_left (β x)).tendsto (Φ x)).comp hx
  have hgn : MemLp (fun x => (n : ℝ) * g x) (ENNReal.ofReal (p / (p - 1))) volume :=
    hg.const_mul (n : ℝ)
  have hint : Integrable (fun x => dot (β x) (Φ x)) (volume.restrict (Q : Set (Fin n → ℝ))) := by
    have hI : Integrable (fun x => (n : ℝ) * g x * ‖Φ x‖) volume :=
      hgn.integrable_mul hΦ.norm
    refine hI.restrict.mono' hfm ?_
    filter_upwards [hβ] with x hx
    rw [Real.norm_eq_abs]
    by_cases hxK : x ∈ thickening d K
    · calc |dot (β x) (Φ x)| ≤ n * (len (β x) * ‖Φ x‖) := PLaplace.abs_dot_le_mul_norm _ _
        _ ≤ n * (g x * ‖Φ x‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hx hxK) (norm_nonneg _)) (Nat.cast_nonneg n)
        _ = n * g x * ‖Φ x‖ := by ring
    · rw [hΦK x fun h => hxK (hKd h)]
      simp [dot]
  have hC : eLpNorm (fun x => (n : ℝ) * g x) (ENNReal.ofReal (p / (p - 1))) volume ≠ ⊤ :=
    hgn.eLpNorm_ne_top
  have hbound : ∀ k, ∫⁻ x, ‖dot (β x)
        (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) x) -
        dot (β x) (Φ x)‖ₑ ∂(volume.restrict (Q : Set (Fin n → ℝ))) ≤
      eLpNorm (fun x => (n : ℝ) * g x) (ENNReal.ofReal (p / (p - 1))) volume *
        eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ - Φ)
          (ENNReal.ofReal p) volume := by
    intro k
    have hNc : Continuous ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) :=
      (ρ k).hasCompactSupport_normed.continuous_convolution_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (ρ k).continuous_normed hΦloc
    have hhm : AEStronglyMeasurable
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ - Φ) volume :=
      hNc.aestronglyMeasurable.sub hΦ.aestronglyMeasurable
    calc ∫⁻ x, ‖dot (β x)
          (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) x) -
          dot (β x) (Φ x)‖ₑ ∂(volume.restrict (Q : Set (Fin n → ℝ)))
        ≤ ∫⁻ x, ‖(n : ℝ) * g x *
          ‖((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ - Φ) x‖‖ₑ
            ∂(volume.restrict (Q : Set (Fin n → ℝ))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hβ] with x hx
          rw [eNorm_le_iff_norm_le, PLaplace.dot_sub_right, Real.norm_eq_abs, Pi.sub_apply]
          refine le_trans ?_ (le_abs_self _)
          by_cases hxK : x ∈ thickening d K
          · calc |dot (β x) (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) x
                - Φ x)|
                ≤ n * (len (β x) * ‖((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
                  volume] Φ) x - Φ x‖) := PLaplace.abs_dot_le_mul_norm _ _
              _ ≤ n * (g x * ‖((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
                  volume] Φ) x - Φ x‖) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hx hxK) (norm_nonneg _)) (Nat.cast_nonneg n)
              _ = n * g x * ‖((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
                  volume] Φ) x - Φ x‖ := by ring
          · rw [hΦK x fun h => hxK (hKd h),
              mollify_eq_zero (ρ k) K Φ hΦK fun h => hxK (hρd k h)]
            simp [dot]
      _ ≤ ∫⁻ x, ‖(n : ℝ) * g x *
          ‖((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ - Φ) x‖‖ₑ :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = eLpNorm (fun x => (n : ℝ) * g x *
          ‖((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ - Φ) x‖) 1 volume :=
          (eLpNorm_one_eq_lintegral_eNorm
            (hgn.aestronglyMeasurable.mul hhm.norm)).symm
      _ ≤ (1 : NNReal) * eLpNorm (fun x => (n : ℝ) * g x) (ENNReal.ofReal (p / (p - 1))) volume *
          eLpNorm (fun x =>
            ‖((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ - Φ) x‖)
            (ENNReal.ofReal p) volume :=
          eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a c : ℝ => a * c) 1 continuous_mul
            hgn.aestronglyMeasurable hhm.norm (ae_of_all _ fun x => by simp [norm_mul])
      _ = eLpNorm (fun x => (n : ℝ) * g x) (ENNReal.ofReal (p / (p - 1))) volume *
          eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ - Φ)
            (ENNReal.ofReal p) volume := by
          rw [ENNReal.coe_one, one_mul, eLpNorm_norm]
          exact hhm
  have hL1 : Tendsto (fun k => ∫⁻ x, ‖dot (β x)
        (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) x) -
        dot (β x) (Φ x)‖ₑ ∂(volume.restrict (Q : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
    have hup := ENNReal.Tendsto.const_mul hNtend (Or.inr hC)
    rw [mul_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => zero_le) hbound
  have hconv := tendsto_integral_of_L1 _ hfm (Eventually.of_forall fun k => (hk k).1) hL1
  exact ⟨hint, ge_of_tendsto' hconv fun k => (hk k).2⟩

/-- A lower power is bounded by the weighted higher power and the complementary power of the weight.
-/
theorem rpow_le_weighted_rpow_add {p s a U L : ℝ} (hs0 : 0 < s) (hsp : s < p) (hU : 0 < U) (hL :
    0 ≤ L) :
    L ^ s ≤ U ^ (-a - 1) * L ^ p + U ^ ((1 + a) * s / (p - s)) := by
  have hp0 : 0 < p := hs0.trans hsp
  have hps : 0 < p - s := sub_pos.2 hsp
  have hp0' : p ≠ 0 := hp0.ne'
  have hps' : p - s ≠ 0 := hps.ne'
  have hA : 0 ≤ U ^ (-a - 1) * L ^ p :=
    mul_nonneg (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg hL _)
  have hB : 0 ≤ U ^ ((1 + a) * s / (p - s)) := Real.rpow_nonneg hU.le _
  have hw1 : 0 ≤ s / p := (div_pos hs0 hp0).le
  have hw2 : 0 ≤ (p - s) / p := (div_pos hps hp0).le
  have hw : s / p + (p - s) / p = 1 := by
    field_simp
    ring
  have key := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hA hB hw
  have e1 : p * (s / p) = s := by field_simp
  have e2 : (-a - 1) * (s / p) + (1 + a) * s / (p - s) * ((p - s) / p) = 0 := by
    field_simp
    ring
  have e : (U ^ (-a - 1) * L ^ p) ^ (s / p) * (U ^ ((1 + a) * s / (p - s))) ^ ((p - s) / p) =
      L ^ s := by
    rw [Real.mul_rpow (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg hL _), ← Real.rpow_mul hU.le,
      ← Real.rpow_mul hL, ← Real.rpow_mul hU.le, e1, mul_right_comm, ← Real.rpow_add hU, e2,
      Real.rpow_zero, one_mul]
  have h1 : s / p ≤ 1 := (div_le_one hp0).2 hsp.le
  have h2 : (p - s) / p ≤ 1 := (div_le_one hp0).2 (by linarith)
  calc L ^ s = _ := e.symm
    _ ≤ s / p * (U ^ (-a - 1) * L ^ p) + (p - s) / p * U ^ ((1 + a) * s / (p - s)) := key
    _ ≤ U ^ (-a - 1) * L ^ p + U ^ ((1 + a) * s / (p - s)) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hA, mul_le_mul_of_nonneg_right h2 hB]

/-- Integrate the pointwise negative-power inequalities once the two terms of the weak test are
integrable and the flux comparison holds. -/
private theorem negativePower_energy_from_flux_bounds {n : ℕ} {p κ a s : ℝ} {N : ℕ}
    (hp1 : 1 < p) (hpN : p ≤ N) (hκ0 : 0 < κ) (ha0 : 0 < a) (hap : a < p - 1)
    (hs0 : 0 < s) (hNs : N * κ * s = a / 2)
    {Q W : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {hp : 1 ≤ p} (hvG : MemSobolevLoc Q p hp v G) {δ : ℝ} (hδ : 0 < δ)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hVc : IsCompact (closure (W : Set (Fin n → ℝ))))
    (hVQ : closure (W : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
    (hdQ : (W : Set (Fin n → ℝ)) ⊆ Q) (hKT : tsupport η ⊆ W)
    (hv0T : ∀ᵐ x ∂(volume.restrict (W : Set (Fin n → ℝ))), 0 ≤ v x)
    (hstT : ∀ᵐ x ∂(volume.restrict (W : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ κ * ν * len ξ ^ (p - 1))
    (hlenV : MemLp (fun x => len (G x)) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    {F : ℝ → ℝ} (hFv : ∀ t, 0 ≤ t → F t = (t + δ) ^ (-a))
    (hFd : ∀ t, 0 ≤ t → deriv F t = -a * (t + δ) ^ (-a - 1))
    {J1 J2 : (Fin n → ℝ) → ℝ}
    (hJ1x : ∀ x, J1 x = η x ^ N * (-deriv F (v x)) * dot (b x (G x)) (G x))
    (hJ2x : ∀ x, J2 x = η x ^ (N - 1) * F (v x) *
      dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1)))
    (hJ1int : Integrable J1 (volume.restrict (W : Set (Fin n → ℝ))))
    (hJ2int : Integrable J2 (volume.restrict (W : Set (Fin n → ℝ))))
    (hJineq : (∫ x in (W : Set (Fin n → ℝ)), J1 x) ≤ N * ∫ x in (W : Set (Fin n → ℝ)), J2 x) :
    Integrable (fun x => η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p))
        (volume.restrict (Q : Set (Fin n → ℝ))) ∧
      (∫ x in (Q : Set (Fin n → ℝ)), η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) ≤
        2 * N * κ * s ^ (1 - p) / a *
          ∫ x in (Q : Set (Fin n → ℝ)),
            (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
  have hp0 : p ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
  have hd0 : 0 < p - 1 - a := by linarith
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero] at hpN
    linarith
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 hN0
  have hlow : ∀ᵐ x ∂(volume.restrict ((W : Set (Fin n → ℝ)))),
      0 ≤ η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p) ∧
        a * ν * (η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) ≤ J1 x := by
    filter_upwards [hv0T, hstT] with x hvx hx
    have hU : 0 < v x + δ := by linarith
    have hl0 := PLaplace.len_nonneg (G x)
    refine ⟨mul_nonneg (pow_nonneg (hη0 x) N)
      (mul_nonneg (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg hl0 p)), ?_⟩
    rw [hJ1x x, hFd _ hvx]
    have hA : 0 ≤ a * η x ^ N * (v x + δ) ^ (-a - 1) :=
      mul_nonneg (mul_nonneg ha0.le (pow_nonneg (hη0 x) N)) (Real.rpow_nonneg hU.le _)
    calc a * ν * (η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p))
        = (a * η x ^ N * (v x + δ) ^ (-a - 1)) * (ν * len (G x) ^ p) := by ring
      _ ≤ (a * η x ^ N * (v x + δ) ^ (-a - 1)) * dot (b x (G x)) (G x) :=
          mul_le_mul_of_nonneg_left (hx (G x)).1 hA
      _ = η x ^ N * -(-a * (v x + δ) ^ (-a - 1)) * dot (b x (G x)) (G x) := by ring
  have hup : ∀ᵐ x ∂(volume.restrict ((W : Set (Fin n → ℝ)))),
      J2 x ≤ κ * ν * s * (η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) +
        κ * ν * s ^ (1 - p) * ((v x + δ) ^ (p - 1 - a) *
          len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) := by
    filter_upwards [hv0T, hstT] with x hvx hx
    have hU : 0 < v x + δ := by linarith
    have hl0 := PLaplace.len_nonneg (G x)
    have hD0 := PLaplace.len_nonneg (fun i => fderiv ℝ η x (Pi.single i 1))
    have hm0 : 0 ≤ η x ^ (N - 1) * (v x + δ) ^ (-a) :=
      mul_nonneg (pow_nonneg (hη0 x) _) (Real.rpow_nonneg hU.le _)
    have hκν : 0 ≤ κ * ν := mul_nonneg hκ0.le hν.le
    have hpt := negativePower_pointwise_energy_le (a := a) (N := (N : ℝ)) hp1 hpN (hη0 x) (hη1
        x) hU hl0 hD0 hs0
    have e1 : η x ^ ((N : ℝ) - 1) = η x ^ (N - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hN1, Nat.cast_one]
    rw [e1, Real.rpow_natCast] at hpt
    rw [hJ2x x, hFv _ hvx]
    calc η x ^ (N - 1) * (v x + δ) ^ (-a) *
          dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1))
        ≤ η x ^ (N - 1) * (v x + δ) ^ (-a) *
          (len (b x (G x)) * len (fun i => fderiv ℝ η x (Pi.single i 1))) :=
          mul_le_mul_of_nonneg_left (PLaplace.dot_le _ _) hm0
      _ ≤ η x ^ (N - 1) * (v x + δ) ^ (-a) *
          (κ * ν * len (G x) ^ (p - 1) * len (fun i => fderiv ℝ η x (Pi.single i 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hx (G x)).2 hD0) hm0
      _ = κ * ν * (η x ^ (N - 1) * (v x + δ) ^ (-a) *
          (len (G x) ^ (p - 1) * len (fun i => fderiv ℝ η x (Pi.single i 1)))) := by ring
      _ ≤ κ * ν * (s * (η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) +
          s ^ (1 - p) * ((v x + δ) ^ (p - 1 - a) *
            len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p)) :=
          mul_le_mul_of_nonneg_left hpt hκν
      _ = _ := by ring
  have hvm : AEMeasurable v (volume.restrict ((W : Set (Fin n → ℝ)))) :=
    (hvG.1 W hVc hVQ).aestronglyMeasurable.aemeasurable
  have he_meas : AEStronglyMeasurable
      (fun x => η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p))
      (volume.restrict ((W : Set (Fin n → ℝ)))) :=
    ((hη.continuous.pow N).measurable.aemeasurable.mul
      (((hvm.add_const δ).pow_const (-a - 1)).mul
        (hlenV.aestronglyMeasurable.aemeasurable.pow_const p))).aestronglyMeasurable
  have he_int : Integrable (fun x => η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p))
      (volume.restrict ((W : Set (Fin n → ℝ)))) := by
    refine (hJ1int.div_const (a * ν)).mono' he_meas ?_
    filter_upwards [hlow] with x hx
    rw [Real.norm_of_nonneg hx.1, le_div_iff₀ (mul_pos ha0 hν)]
    linarith [hx.2]
  have hTfin : volume ((W : Set (Fin n → ℝ))) ≠ ⊤ :=
    ((measure_mono (μ := volume) (subset_closure (s := (W : Set (Fin n → ℝ))))).trans_lt
      hVc.measure_lt_top).ne
  have hUd : IntegrableOn (fun x => (v x + δ) ^ (p - 1 - a)) ((W : Set (Fin n → ℝ))) :=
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
      (volume.restrict ((W : Set (Fin n → ℝ)))) :=
    Integrable.mul_bdd (c := CB) hUd hB_cont.aestronglyMeasurable (ae_of_all _ fun x => hCB x)
  have h1 : a * ν * ∫ x in (W : Set (Fin n → ℝ)),
      η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p) ≤
      ∫ x in (W : Set (Fin n → ℝ)), J1 x := by
    rw [← integral_const_mul]
    exact integral_mono_ae (he_int.const_mul _) hJ1int (hlow.mono fun x hx => hx.2)
  have h3 : (∫ x in (W : Set (Fin n → ℝ)), J2 x) ≤
      κ * ν * s * (∫ x in (W : Set (Fin n → ℝ)),
        η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) +
      κ * ν * s ^ (1 - p) * ∫ x in (W : Set (Fin n → ℝ)),
        (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (he_int.const_mul _) (hB_int.const_mul _)]
    exact integral_mono_ae hJ2int ((he_int.const_mul _).add (hB_int.const_mul _)) hup
  have hXQ : (∫ x in (Q : Set (Fin n → ℝ)), η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) =
      ∫ x in (W : Set (Fin n → ℝ)),
        η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hdQ
      fun x hx => ?_
    change η x ^ N * _ = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKT h), zero_pow hN0, zero_mul]
  have hYQ : (∫ x in (Q : Set (Fin n → ℝ)), (v x + δ) ^ (p - 1 - a) *
        len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) =
      ∫ x in (W : Set (Fin n → ℝ)), (v x + δ) ^ (p - 1 - a) *
        len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hdQ
      fun x hx => ?_
    have h0 : fderiv ℝ η x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKT (tsupport_fderiv_subset ℝ h))
    change (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p = 0
    simp [h0, len, dot, Real.zero_rpow hp0]
  have hXint : Integrable (fun x => η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p))
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    IntegrableOn.of_forall_sdiff_eq_zero he_int Q.isOpen.measurableSet fun x hx => by
      change η x ^ N * _ = 0
      rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hKT h), zero_pow hN0, zero_mul]
  refine ⟨hXint, ?_⟩
  rw [hXQ, hYQ]
  have h4 := h1.trans (hJineq.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg N)))
  have h5 : (N : ℝ) * (κ * ν * s * (∫ x in (W : Set (Fin n → ℝ)),
        η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) +
      κ * ν * s ^ (1 - p) * ∫ x in (W : Set (Fin n → ℝ)),
        (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) =
      (N * κ * s) * ν * (∫ x in (W : Set (Fin n → ℝ)),
        η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) +
      N * κ * ν * s ^ (1 - p) * ∫ x in (W : Set (Fin n → ℝ)),
        (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by ring
  rw [h5, hNs] at h4
  have h6 : ν * (a * ∫ x in (W : Set (Fin n → ℝ)),
        η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) ≤
      ν * (2 * N * κ * s ^ (1 - p) * ∫ x in (W : Set (Fin n → ℝ)),
        (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p) := by
    linarith
  have h7 := le_of_mul_le_mul_left h6 hν
  rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
  linarith


/-- The negative-power Caccioppoli estimate controls weighted gradient energy by the cutoff error.
-/
theorem negativePower_energy_le {n : ℕ} {p κ a s : ℝ} {N : ℕ} (hp1 : 1 < p) (hpN : p ≤ N) (hκ0 :
    0 < κ)
    (ha0 : 0 < a) (hap : a < p - 1) (hs0 : 0 < s) (hNs : N * κ * s = a / 2)
    {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hstruct : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ κ * ν * len ξ ^ (p - 1))
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hsup : IsSupersolution Q p b v G)
    (hv0 : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), 0 ≤ v y) {δ : ℝ} (hδ : 0 < δ)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ))) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) :
    Integrable (fun x => η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p))
        (volume.restrict (Q : Set (Fin n → ℝ))) ∧
      (∫ x in (Q : Set (Fin n → ℝ)), η x ^ N * ((v x + δ) ^ (-a - 1) * len (G x) ^ p)) ≤
        2 * N * κ * s ^ (1 - p) / a *
          ∫ x in (Q : Set (Fin n → ℝ)),
            (v x + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
  have hp0 : p ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
  have hpm : 0 < p - 1 := sub_pos.2 hp1
  have hd0 : 0 < p - 1 - a := by linarith
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero] at hpN
    linarith
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 hN0
  obtain ⟨hp1', hvG, hsignG⟩ := hsup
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
  have hw := lipschitz_comp_locJet hp1' hvG hKF
  have hζ : ContDiff ℝ ∞ fun x => η x ^ N := hη.pow N
  have hζc : HasCompactSupport fun x => η x ^ N :=
    hηc.comp_left (g := fun t : ℝ => t ^ N) (zero_pow hN0)
  have hζd : ∀ x, (fun i => fderiv ℝ (fun y => η y ^ N) x (Pi.single i 1)) =
      ((N : ℝ) * η x ^ (N - 1)) • fun i => fderiv ℝ η x (Pi.single i 1) := by
    intro x
    have h := ((hη.differentiable (by simp)) x).hasFDerivAt.pow N
    rw [h.fderiv]
    funext i
    simp [nsmul_eq_mul]
  have hφjet : MemSobolevLoc Q p hp1' (fun x => η x ^ N * (F ∘ v) x)
      (fun x => η x ^ N • (deriv F (v x) • G x) +
        (F ∘ v) x • (((N : ℝ) * η x ^ (N - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) := by
    have e : (fun x => η x ^ N • (deriv F (v x) • G x) +
        (F ∘ v) x • (((N : ℝ) * η x ^ (N - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) =
        fun x => η x ^ N • (deriv F (v x) • G x) +
          (F ∘ v) x • fun i => fderiv ℝ (fun y => η y ^ N) x (Pi.single i 1) :=
      funext fun x => by rw [hζd x]
    rw [e]
    exact PLaplace.smooth_mul_locJet hw hζ hζc
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have hφ0 : ∀ x, 0 ≤ η x ^ N * (F ∘ v) x := fun x =>
    mul_nonneg (pow_nonneg (hη0 x) N) (hFpos (v x)).le
  have hφK : ∀ x, x ∉ tsupport η → η x ^ N * (F ∘ v) x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_pow hN0, zero_mul]
  have hΦK : ∀ x, x ∉ tsupport η → η x ^ N • (deriv F (v x) • G x) +
      (F ∘ v) x • (((N : ℝ) * η x ^ (N - 1)) • fun i => fderiv ℝ η x (Pi.single i 1)) = 0 :=
    fun x hx => by
      have h1 : fderiv ℝ η x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
      rw [image_eq_zero_of_notMem_tsupport hx, h1]
      simp only [zero_pow hN0, zero_smul, zero_add, zero_apply]
      rw [show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl, smul_zero, smul_zero]
  have hφm := PLaplace.memLp_of_restrict hVm (hφjet.1 W hVc hVQ)
    fun x hx => hφK x fun h => hx (hKT h)
  have hΦm := PLaplace.memLp_of_restrict hVm (hφjet.2.1 W hVc hVQ)
    fun x hx => hΦK x fun h => hx (hKT h)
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
  have hsg := integral_dot_signedPower_nonneg hp1 hK hd hdQ hφ0 hφK hΦK hφjet.2.2
      (hφm.locallyIntegrable hP1) hΦm hg
    hβ hsignG
  obtain ⟨J1, hJ1⟩ : ∃ J1 : (Fin n → ℝ) → ℝ,
      J1 = fun x => η x ^ N * (-deriv F (v x)) * dot (b x (G x)) (G x) := ⟨_, rfl⟩
  obtain ⟨J2, hJ2⟩ : ∃ J2 : (Fin n → ℝ) → ℝ, J2 = fun x => η x ^ (N - 1) * F (v x) *
      dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1)) := ⟨_, rfl⟩
  have hJ1x : ∀ x, J1 x = η x ^ N * (-deriv F (v x)) * dot (b x (G x)) (G x) := fun x => by
    rw [hJ1]
  have hJ2x : ∀ x, J2 x = η x ^ (N - 1) * F (v x) *
      dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1)) := fun x => by
    rw [hJ2]
  have hexp : ∀ x, dot (b x (G x)) (η x ^ N • (deriv F (v x) • G x) +
      (F ∘ v) x • (((N : ℝ) * η x ^ (N - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) =
      -J1 x + N * J2 x := fun x => by
    rw [PLaplace.dot_expand, hJ1x, hJ2x, Function.comp_apply]
    ring
  have hSK : ∀ x, x ∉ tsupport η → dot (b x (G x)) (η x ^ N • (deriv F (v x) • G x) +
      (F ∘ v) x • (((N : ℝ) * η x ^ (N - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) = 0 :=
    fun x hx => by
      rw [hΦK x hx]
      simp [dot]
  have hS_int : Integrable (fun x => dot (b x (G x)) (η x ^ N • (deriv F (v x) • G x) +
      (F ∘ v) x • (((N : ℝ) * η x ^ (N - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    IntegrableOn.mono_set hsg.1 hdQ
  have hSμ : 0 ≤ ∫ x in thickening (d₀ / 2) (tsupport η), dot (b x (G x))
      (η x ^ N • (deriv F (v x) • G x) +
        (F ∘ v) x • (((N : ℝ) * η x ^ (N - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hdQ
      (fun x hx => hSK x fun h => hx.2 (hKT h))]
    exact hsg.2
  have hDη_int : Integrable (fun x => dot (b x (G x)) (fun i => fderiv ℝ η x (Pi.single i 1)))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    IntegrableOn.mono_set (hsignG η hη hηc hηQ hη0).1 hdQ
  have hJ2int : Integrable J2 (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    rw [hJ2]
    refine hDη_int.bdd_mul (c := 1 * (δ / 2) ^ (-a))
      ((hη.continuous.pow (N - 1)).aestronglyMeasurable.mul
        (hw.1 W hVc hVQ).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one
    · rw [Real.norm_of_nonneg (pow_nonneg (hη0 x) _)]
      exact pow_le_one₀ (hη0 x) (hη1 x)
    · change ‖F (v x)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_pos (hFpos _)]
      exact hFle _
  have hJ1int : Integrable J1 (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    have e : J1 = fun x => N * J2 x - dot (b x (G x)) (η x ^ N • (deriv F (v x) • G x) +
        (F ∘ v) x • (((N : ℝ) * η x ^ (N - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) := by
      funext x
      rw [hexp x]
      ring
    rw [e]
    exact (hJ2int.const_mul (N : ℝ)).sub hS_int
  have hSeq : ∫ x in thickening (d₀ / 2) (tsupport η), dot (b x (G x))
      (η x ^ N • (deriv F (v x) • G x) +
        (F ∘ v) x • (((N : ℝ) * η x ^ (N - 1)) • fun i => fderiv ℝ η x (Pi.single i 1))) =
      -(∫ x in thickening (d₀ / 2) (tsupport η), J1 x) +
        N * ∫ x in thickening (d₀ / 2) (tsupport η), J2 x := by
    calc _ = ∫ x in thickening (d₀ / 2) (tsupport η), (-J1 x + N * J2 x) :=
          integral_congr_ae (ae_of_all _ hexp)
      _ = (∫ x in thickening (d₀ / 2) (tsupport η), -J1 x) +
            ∫ x in thickening (d₀ / 2) (tsupport η), (N : ℝ) * J2 x :=
          integral_add hJ1int.neg (hJ2int.const_mul (N : ℝ))
      _ = _ := by rw [integral_neg, integral_const_mul]
  have hv0T : ∀ᵐ x ∂(volume.restrict (thickening (d₀ / 2) (tsupport η))), 0 ≤ v x :=
    ae_restrict_of_ae_restrict_of_subset hdQ hv0
  have hstT := ae_restrict_of_ae_restrict_of_subset hdQ hstruct
  have hJineq : (∫ x in thickening (d₀ / 2) (tsupport η), J1 x) ≤
      N * ∫ x in thickening (d₀ / 2) (tsupport η), J2 x := by
    linarith [hSμ, hSeq]
  exact negativePower_energy_from_flux_bounds (W := W) hp1 hpN hκ0 ha0 hap hs0 hNs hν hvG hδ
    hη hηc hη0 hη1 hVc hVQ hdQ hKT hv0T hstT hlenV hFv hFd hJ1x hJ2x hJ1int hJ2int hJineq


end PLaplace
