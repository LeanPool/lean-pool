/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ApertureSpectrum
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
import all LeanPool.FermiWindowDepletion.C181Broader.ForwardTransfer
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Laurent Exterior Floor -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal FourierTransform InnerProductSpace

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the exact Laurent exterior bound. -/
local instance exactExteriorHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance exactExteriorHaarProbability : IsProbabilityMeasure (volume : Measure
  UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem fixedCell_forwardTorusSource_coeff {d : ℕ} (K : Finset (LaurentModes d))
    (b : LaurentModes d → ℂ) (k : LaurentModes d) :
    UnitAddTorus.mFourierCoeff (forwardTorusSource K b) k = if k ∈ K then b k else 0 := by
  classical
  have hk (i : LaurentModes d) :
      eq10TorusCoeff k (UnitAddTorus.mFourierBasis i : UnitCellL2 d) =
        if k = i then 1 else 0 := by
    rw [eq10TorusCoeff_apply, ← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_apply_apply]
    exact (orthonormal_iff_ite.mp UnitAddTorus.mFourierBasis.orthonormal) k i
  rw [← eq10TorusCoeff_apply, forwardTorusSource, map_sum]
  simp only [map_smul, hk, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

/-- The actual restriction chart on a Laurent polynomial gives the same exterior
energy as the normalized Haar complement of the fixed physical aperture. -/
private theorem fixedCell_laurent_exterior_energy {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (hH : MeasurableSet H)
    (inside : H ⊆ centralSpatialCell hh) (p : LaurentCoeffs d) :
    let g := forwardTorusSource p.coeff.support p.coeff
    let U := fixedCellAngularWindow hh H
    ‖g‖ ^ 2 - ‖scaledApertureRestriction hh H inside g‖ ^ 2 =
      ∫ t in Uᶜ, ‖fixedCellLaurentAt t p‖ ^ 2 := by
  dsimp only
  let g := forwardTorusSource p.coeff.support p.coeff
  let U := fixedCellAngularWindow hh H
  let W : UnitAddTorus (Fin d) → ℝ := fun t => ‖fixedCellLaurentAt t p‖ ^ 2
  have rep : ⇑g =ᵐ[volume] (fun t => fixedCellLaurentAt t p) := by
    simpa only [g, fixedCellLaurentAt_readback, Finsupp.sum] using
      forwardTorusSource_rep p.coeff.support p.coeff
  have hI : Integrable W volume := by
    have hc : Continuous W := (fixedCellLaurentAt_continuous p).norm.pow 2
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ful : ‖g‖ ^ 2 = ∫ t, W t := C182TriadOp.normSq_of_rep g rep
  have hU : MeasurableSet U := fixedCellAngularWindow_measurable hh hH
  let J : Set (PhysicalSpace d) := centralSpatialCell hh
  let m : Measure (PhysicalSpace d) := normalizationMass h d • volume.restrict J
  let Q := quotientAtPhysical (d := d) hh
  have hQ : MeasurePreserving Q m volume := quotientAtPhysical_preserves hh
  have hpre : Q ⁻¹' U ∩ J = H := by
    ext x
    constructor
    · rintro ⟨hx, hxJ⟩
      change centralRepresentative hh (Q x) ∈ H at hx
      rwa [centralRepresentative_left_inv hh hxJ] at hx
    · intro hx
      refine ⟨?_, inside hx⟩
      change centralRepresentative hh (Q x) ∈ H
      rwa [centralRepresentative_left_inv hh (inside hx)]
  have hr : m.restrict (Q ⁻¹' U) = normalizationMass h d • volume.restrict H := by
    change (normalizationMass h d • (volume : Measure (PhysicalSpace d)).restrict J).restrict _ = _
    rw [Measure.restrict_smul, Measure.restrict_restrict (hQ.measurable hU), hpre]
  have hmapped : AEStronglyMeasurable W (Measure.map Q m) := by
    rw [hQ.map_eq]
    exact hI.aestronglyMeasurable
  have hchange := setIntegral_map hU hmapped hQ.measurable.aemeasurable
  rw [hQ.map_eq, hr] at hchange
  have rest := C182TriadOp.normSq_of_rep (scaledApertureRestriction hh H inside g)
    (scaledApertureRestriction_actual_readback hh H inside g _ rep)
  have ins : ‖scaledApertureRestriction hh H inside g‖ ^ 2 = ∫ t in U, W t := by
    calc
      _ = ∫ x in H, ‖(Real.sqrt (h ^ d) : ℂ) * fixedCellLaurentAt (Q x) p‖ ^ 2 := rest
      _ = ∫ x, W (Q x) ∂(normalizationMass h d • volume.restrict H) := by
        simp_rw [W, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (pow_nonneg hh.le d)]
        rw [integral_smul_measure, normalizationMass,
          ENNReal.toReal_ofReal (pow_nonneg hh.le d), smul_eq_mul, integral_const_mul]
      _ = _ := hchange.symm
  rw [ful, ins]
  linarith only [integral_add_compl hU hI]

-- Use the ordinary default heartbeat budget.
/-- Linear log lower bound for every monic Laurent competitor on the exact
closed exterior of the physical aperture, using the existing printed spread
and plane floor. B only provides an auxiliary plane frequency padding; all
torus characters are those of F and the measured aperture is unchanged. -/
theorem fixedCell_hard_sup_log_lower_of_printed_padding {d : ℕ} (hd : 0 < d)
    {L R δ κ M A : ℝ} (hL : 0 < L) (hR : 1 ≤ R) (hδ : 1 ≤ δ * L / 64)
    (hM : 1 ≤ M) (hA : 0 ≤ A) (hScale : δ * L = 2 * Real.pi * κ * R)
    (hRate : C182LargeR.shiftRate M A + Real.log (8 * ((64 / Real.pi) * (d : ℝ)) ^ 2) ≤
      (Real.pi * Real.log 4) * κ / 16)
    (H : Set (PhysicalSpace d)) (hH : MeasurableSet H) (hBound : ∀ x ∈ H, ‖x‖ ≤ A * R)
    (hCell : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL))
    (F B : Set (PhysicalSpace d)) (hB : MeasurableSet B)
    (hPad : ∀ u ∈ F, ∀ x : PhysicalSpace d, (∀ i, |x.ofLp i| ≤ δ) → u + x ∈ B)
    (hFreq : ∀ x ∈ eq10CycleBand B, ‖x‖ ≤ M)
    (p : LaurentCoeffs d) (k : LaurentModes d) (hMonic : p.coeff k = 1)
    (hGrade : ∀ i ∈ p.coeff.support, (2 * Real.pi) • forwardCycleMode L⁻¹ i ∈ F) :
    let E := (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ
    0 < fixedCellHardSup E p ∧
      -(C182LargeR.shiftRate M A * R + Real.log 8) / 2 ≤ Real.log (fixedCellHardSup E p) := by
  classical
  dsimp only
  let hh := inv_pos.mpr hL
  let K := p.coeff.support
  let U := fixedCellAngularWindow hh H
  let E := (interior U)ᶜ
  let g := forwardTorusSource K p.coeff
  let v : eq10TorusBand K := ⟨g, (eq10TorusBand_iff K g).mpr (fun j hj => by
    rw [fixedCell_forwardTorusSource_coeff, ite_eq_right hj])⟩
  let G := eq10TorusInside hh K H inside
  let C := C182LargeR.shiftRate M A
  let e := Real.exp (-C * R)
  let m := fixedCellHardSup E p
  have hk : k ∈ K := Finsupp.mem_support_iff.mpr (by simp [hMonic])
  have normv : 1 ≤ ‖v‖ := by
    have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (UnitAddTorus.mFourierBasis.repr g) k
    rw [UnitAddTorus.mFourierBasis_repr, fixedCell_forwardTorusSource_coeff,
      ite_eq_left hk, hMonic, norm_one, LinearIsometryEquiv.norm_map] at h
    exact h
  have hEq : ‖v‖ ^ 2 - ‖G v‖ ^ 2 = ∫ t in Uᶜ, ‖fixedCellLaurentAt t p‖ ^ 2 :=
    fixedCell_laurent_exterior_energy hh H hH inside p
  have d0 : 0 ≤ ‖v‖ ^ 2 - ‖G v‖ ^ 2 := by
    rw [hEq]
    exact integral_nonneg fun _ => sq_nonneg _
  let q := (‖v‖ ^ 2 - ‖G v‖ ^ 2) / ‖v‖ ^ 2
  have vsq : 0 < ‖v‖ ^ 2 := pow_pos (zero_lt_one.trans_le normv) _
  have q0 : 0 ≤ q := div_nonneg d0 vsq.le
  have qdef : q * ‖v‖ ^ 2 = ‖v‖ ^ 2 - ‖G v‖ ^ 2 := div_mul_cancel₀ _ vsq.ne'
  have e0 : 0 < e := Real.exp_pos _
  have e1 : e ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (C182LargeR.shiftRate_pos hM hA).le) (zero_le_one.trans hR))
  have floor : e / 8 ≤ q := by
    by_cases hq : q ≤ 1 / 4
    · let S := eq10PrintedForwardBand hL δ hδ K F B hB hGrade hPad v
      have t := eq10PrintedForwardBand_leakage hd hL hR hδ hM hA hScale hRate
        K H hH hBound hCell inside F B hB hGrade hPad hFreq q q0 hq v qdef.symm.le
      change ‖v‖ ^ 2 / 4 ≤ ‖S‖ ^ 2 ∧
        ‖S‖ ^ 2 - ‖eq10PlaneInside B H S‖ ^ 2 ≤ (8 * q) * ‖S‖ ^ 2 at t
      have hs2 : 0 < ‖S‖ ^ 2 := (div_pos vsq (by norm_num)).trans_le t.1
      let f := (S : PhysicalL2 d)
      have sSupp : ∀ᵐ x ∂volume, x ∉ eq10CycleBand B →
          (𝓕 f : PhysicalL2 d) x = 0 := (eq10PlaneBand_iff hB f).mp S.property
      have hfl := C182LargeR.finite_shift_exponential_floor hd hM hA hR hFreq hBound hH f sSupp
      have same : C182TriadOp.restrictL2 volume Hᶜ f =
          LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 Hᶜ f := by
        apply Lp.ext
        exact (C182TriadOp.restrictL2_rep _ _ _).trans (LpToLpRestrictCLM_coeFn ℂ Hᶜ f).symm
      rw [same, ← physicalPlane_aperture_sq_split H hH f] at hfl
      change e * ‖S‖ ^ 2 ≤ ‖S‖ ^ 2 - ‖eq10PlaneInside B H S‖ ^ 2 at hfl
      have hb := le_of_mul_le_mul_right (hfl.trans t.2) hs2
      linarith only [hb]
    · linarith only [e1, not_le.mp hq]
  have ext : e / 8 ≤ ∫ t in Uᶜ, ‖fixedCellLaurentAt t p‖ ^ 2 := by
    have hv1 : 1 ≤ ‖v‖ ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one normv 2
    have hmul := mul_le_mul_of_nonneg_left hv1 (show 0 ≤ e / 8 by positivity)
    have hq := mul_le_mul_of_nonneg_right floor vsq.le
    rw [qdef, hEq] at hq
    simpa only [mul_one] using hmul.trans hq
  have hcomp : IsCompact E := (isOpen_interior.isClosed_compl : IsClosed E).isCompact
  have hcont := (fixedCellLaurentAt_continuous p).norm
  have hb := (hcomp.image hcont).bddAbove
  have hi (t : UnitAddTorus (Fin d)) (ht : t ∈ E) : ‖fixedCellLaurentAt t p‖ ≤ m :=
    le_csSup hb ⟨t, ht, rfl⟩
  have m0 : 0 ≤ m := by
    by_cases he : E.Nonempty
    · obtain ⟨t, ht⟩ := he
      exact (norm_nonneg _).trans (hi t ht)
    · simp [m, fixedCellHardSup, Set.not_nonempty_iff_eq_empty.mp he]
  have hU := fixedCellAngularWindow_measurable (d := d) hh hH
  have hI : Integrable (fun t => ‖fixedCellLaurentAt t p‖ ^ 2) volume :=
    (hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have up : (∫ t in Uᶜ, ‖fixedCellLaurentAt t p‖ ^ 2) ≤ m ^ 2 := by
    calc
      _ ≤ ∫ _t in Uᶜ, m ^ 2 := by
        apply integral_mono_ae hI.restrict (integrable_const _)
        filter_upwards [ae_restrict_mem hU.compl] with t ht
        exact pow_le_pow_left₀ (norm_nonneg _) (hi t (compl_subset_compl.mpr interior_subset ht)) 2
      _ = volume.real Uᶜ * m ^ 2 := by
        rw [integral_const, smul_eq_mul, measureReal_restrict_apply MeasurableSet.univ, univ_inter]
      _ ≤ m ^ 2 := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (measureReal_le_one (μ := volume) (s := Uᶜ)) (sq_nonneg m)
  have eSq : (Real.exp (-(C * R + Real.log 8) / 2)) ^ 2 = e / 8 := by
    rw [← Real.exp_nat_mul, show (↑(2 : ℕ) : ℝ) * (-(C * R + Real.log 8) / 2) =
      -C * R - Real.log 8 by push_cast; ring, Real.exp_sub, Real.exp_log (by norm_num)]
  have exple : Real.exp (-(C * R + Real.log 8) / 2) ≤ m := by
    apply (sq_le_sq₀ (Real.exp_nonneg _) m0).mp
    rw [eSq]
    exact ext.trans up
  refine ⟨(Real.exp_pos _).trans_le exple, ?_⟩
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) exple

end C181Broader
