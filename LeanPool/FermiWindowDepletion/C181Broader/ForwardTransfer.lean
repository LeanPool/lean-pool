/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ForwardSincSpectrum
public import LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
public import LeanPool.FermiWindowDepletion.C182LargeR.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Forward Transfer -/

public section
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal FourierTransform

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the forward transfer. -/
local instance forwardTransferHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Finite source in the actual normalized torus basis. -/
@[expose] def forwardTorusSource {d : ℕ} (K : Finset (Fin d → ℤ))
    (b : (Fin d → ℤ) → ℂ) : UnitCellL2 d :=
  ∑ k ∈ K, b k • (UnitAddTorus.mFourierBasis k)

private theorem forwardTorusSource_rep {d : ℕ} (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ) :
    ⇑(forwardTorusSource K b) =ᵐ[volume] fun z => ∑ k ∈ K, b k * UnitAddTorus.mFourier k z := by
  apply (Lp.coeFn_fun_finsetSum K (fun k => b k • (UnitAddTorus.mFourierBasis k))).trans
  have parts (k : Fin d → ℤ) :
      ⇑(b k • (UnitAddTorus.mFourierBasis k) : UnitCellL2 d) =ᵐ[volume]
        fun z => b k * UnitAddTorus.mFourier k z := by
    have hk : ⇑(UnitAddTorus.mFourierBasis k : UnitCellL2 d) =ᵐ[volume] UnitAddTorus.mFourier k
      := by
      rw [congrFun UnitAddTorus.coe_mFourierBasis k]
      exact UnitAddTorus.coeFn_mFourierLp 2 k
    filter_upwards [Lp.coeFn_smul (b k) (UnitAddTorus.mFourierBasis k), hk] with z h₁ h₂
    simpa only [Pi.smul_apply, smul_eq_mul, h₂] using h₁
  have hsum : (∑ k ∈ K, ⇑(b k • (UnitAddTorus.mFourierBasis k) : UnitCellL2 d)) =ᵐ[volume]
      ∑ k ∈ K, (fun z => b k * UnitAddTorus.mFourier k z) :=
    eventuallyEq_sum (fun k _ => parts k)
  filter_upwards [hsum] with x hx
  simpa only [Finset.sum_apply] using hx

/-- The physical Fourier coefficients include the built-in Haar isometry. -/
@[expose] def physicalForwardCoefficients {d : ℕ} (h : ℝ) (b : (Fin d → ℤ) → ℂ) :
    (Fin d → ℤ) → ℂ :=
  fun k => (Real.sqrt (h ^ d) : ℂ) * b k

theorem torusForward_readback {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (inside : H ⊆ centralSpatialCell hh)
    (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ) :
    ⇑(scaledApertureRestriction hh H inside (forwardTorusSource K b)) =ᵐ[volume.restrict H]
      forwardTorusPolynomial h K (physicalForwardCoefficients h b) := by
  refine (scaledApertureRestriction_actual_readback hh H inside (forwardTorusSource K b)
    _ (forwardTorusSource_rep K b)).trans (Filter.Eventually.of_forall ?_)
  intro x
  simp only [forwardTorusPolynomial, Finset.mul_sum, physicalForwardCoefficients, mul_assoc]

private theorem forwardRegionalEnergy_normSq {d : ℕ} (H : Set (ForwardSpace d))
    (u : Lp ℂ 2 (volume.restrict H)) {f : ForwardSpace d → ℂ} (hf : ⇑u =ᵐ[volume.restrict H] f) :
    forwardRegionalEnergy f H = ENNReal.ofReal (‖u‖ ^ 2) := by
  have hI : Integrable (fun x => ‖u x‖ ^ 2) (volume.restrict H) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  calc
    _ = ∫⁻ x in H, ENNReal.ofReal (‖u x‖ ^ 2) := by
      apply lintegral_congr_ae
      filter_upwards [hf] with x h
      rw [← h, ENNReal.ofReal_pow (norm_nonneg _)]
    _ = ENNReal.ofReal (∫ x in H, ‖u x‖ ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ => sq_nonneg
        _)).symm
    _ = _ := congrArg ENNReal.ofReal (C182TriadOp.normSq_of_rep u Filter.EventuallyEq.rfl).symm

private theorem floorPaddingNumerical {d : ℕ} (hd : 0 < d)
    {L R δ K C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hScale : δ * L = 2 * Real.pi * K * R)
    (hK : C + Real.log (8 * ((64 / Real.pi) * (d : ℝ)) ^ 2) ≤ (Real.pi * Real.log 4) * K / 16) :
    let e := (64 / Real.pi) * (d : ℝ) * Real.exp (-Real.log 4 * (δ * L / 64))
    0 ≤ e ∧ e ≤ 2 / 5 ∧ e ^ 2 ≤ Real.exp (-C * R) / 8 := by
  dsimp only
  let D := (64 / Real.pi) * (d : ℝ)
  let e := D * Real.exp (-Real.log 4 * (δ * L / 64))
  change 0 ≤ e ∧ e ≤ 2 / 5 ∧ e ^ 2 ≤ Real.exp (-C * R) / 8
  have hdR : 1 ≤ (d : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (Nat.ne_of_gt hd))
  have hD : 1 ≤ D := by
    dsimp only [D]
    have hπ : 1 ≤ 64 / Real.pi := (le_div_iff₀ Real.pi_pos).2 (by linarith only [Real.pi_lt_four])
    nlinarith only [mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg d), hdR]
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hLog : 0 ≤ Real.log (8 * D ^ 2) := Real.log_nonneg (by
    have := one_le_pow₀ hD (n := 2)
    linarith only [this])
  change C + Real.log (8 * D ^ 2) ≤ (Real.pi * Real.log 4) * K / 16 at hK
  have hRate : Real.log (8 * D ^ 2) ≤ ((Real.pi * Real.log 4) * K / 16 - C) * R := by
    exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR hLog :
      Real.log (8 * D ^ 2) ≤ Real.log (8 * D ^ 2) * R).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hK]) (by linarith only [hR]))
  have hExp : Real.exp (-2 * Real.log 4 * (δ * L / 64)) ≤
      Real.exp (-C * R) / (8 * D ^ 2) := by
    rw [← Real.exp_log (show 0 < 8 * D ^ 2 by positivity), ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    rw [hScale]
    nlinarith only [hRate]
  have hNon : 0 ≤ e := by dsimp [e]; positivity
  have hS : e ^ 2 ≤ Real.exp (-C * R) / 8 := by
    calc
      _ = D ^ 2 * Real.exp (-2 * Real.log 4 * (δ * L / 64)) := by
        dsimp only [e]
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      _ ≤ D ^ 2 * (Real.exp (-C * R) / (8 * D ^ 2)) :=
        mul_le_mul_of_nonneg_left hExp (sq_nonneg _)
      _ = _ := by field_simp [hD0.ne']
  have hE1 : Real.exp (-C * R) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hC (by linarith only [hR]))
  have hSmall : e ≤ 2 / 5 := by
    by_contra! heBig
    have heSq := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2 / 5) hNon).mpr heBig
    linarith only [heSq, hS, hE1]
  exact ⟨hNon, hSmall, hS⟩

/-- The same printed forward vector is tested by the physical exterior floor
and the actual aperture Gram. The 8 is a relative defect constant, not an
absolute exterior estimate. The hypotheses record the fixed band and aperture
bounds and the paper's order of K, padding and small-cell choices. -/
theorem forwardSincTransfer_leakage {d : ℕ} (hd : 0 < d)
    {L R δ κ M A : ℝ} (hL : 0 < L) (hR : 1 ≤ R) (hδ : 1 ≤ δ * L / 64)
    (hM : 1 ≤ M) (hA : 0 ≤ A)
    (hScale : δ * L = 2 * Real.pi * κ * R)
    (hK : C182LargeR.shiftRate M A + Real.log (8 * ((64 / Real.pi) * (d : ℝ)) ^ 2) ≤
      (Real.pi * Real.log 4) * κ / 16)
    (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ)
    (H : Set (ForwardSpace d)) (hH : MeasurableSet H) (hBound : ∀ x ∈ H, ‖x‖ ≤ A * R)
    (hCell : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL))
    (Fminus F : Set (ForwardSpace d))
    (hBand : ∀ k ∈ K, (2 * Real.pi) • forwardCycleMode L⁻¹ k ∈ Fminus)
    (hPad : ∀ u ∈ Fminus, ∀ v : ForwardSpace d, (∀ i, |v.ofLp i| ≤ δ) → u + v ∈ F)
    (hFreq : ∀ p : ForwardSpace d, (2 * Real.pi) • p ∈ F → ‖p‖ ≤ M)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 4)
    (sourceLeak : ‖forwardTorusSource K b‖ ^ 2 -
      ‖scaledApertureRestriction (inv_pos.mpr hL) H inside (forwardTorusSource K b)‖ ^ 2 ≤
      q * ‖forwardTorusSource K b‖ ^ 2) :
    let β := 32 / L
    let m := ⌊δ * L / 64⌋₊
    let a := β / (2 * Real.pi)
    let n := 2 * m - 1
    let c := printSincNormalizer β m
    let S := forwardSincSpread L L⁻¹ a n c K (physicalForwardCoefficients L⁻¹ b)
    ‖forwardTorusSource K b‖ ^ 2 / 4 ≤ ‖S‖ ^ 2 ∧
      ‖S‖ ^ 2 - ‖LpToLpRestrictCLM (ForwardSpace d) ℂ ℂ volume 2 H S‖ ^ 2 ≤
        (8 * q) * ‖S‖ ^ 2 := by
  dsimp only
  let C := C182LargeR.shiftRate M A
  let e := (64 / Real.pi) * (d : ℝ) * Real.exp (-Real.log 4 * (δ * L / 64))
  let β := 32 / L
  let m := ⌊δ * L / 64⌋₊
  let a := β / (2 * Real.pi)
  let n := 2 * m - 1
  let c := printSincNormalizer β m
  let g := forwardTorusSource K b
  let b' := physicalForwardCoefficients L⁻¹ b
  let P := forwardTorusPolynomial L⁻¹ K b'
  let V := forwardSincSpread L L⁻¹ a n c K b'
  let W := forwardSincWindow (d := d) L a n c
  let j := scaledApertureRestriction (inv_pos.mpr hL) H inside
  let E := C182TriadOp.restrictL2 (volume : Measure (ForwardSpace d)) Hᶜ
  let T := forwardCentralTile (d := d) L
  let T₀ := centralSpatialCell (d := d) (inv_pos.mpr hL)
  change ‖g‖ ^ 2 / 4 ≤ ‖V‖ ^ 2 ∧
    ‖V‖ ^ 2 - ‖LpToLpRestrictCLM (ForwardSpace d) ℂ ℂ volume 2 H V‖ ^ 2 ≤ (8 * q) * ‖V‖ ^ 2
  obtain ⟨ha, hc, hEven, hInt, hMass, hRadius, hW⟩ := forwardPrintedWindow_geometry (d := d) hL δ
    hδ
  obtain ⟨he0, he1, heSq⟩ := floorPaddingNumerical hd hR (C182LargeR.shiftRate_pos hM hA).le
    hScale hK
  have he : e ≤ 1 := he1.trans (by norm_num)
  have win : ∀ x ∈ H, 1 - e ≤ ‖W x‖ := fun x hx => hW x (hCell x hx)
  have hTile : T = T₀ := by
    ext x
    refine Iff.trans ?_ (centralSpatialCell_inv_iff hL x).symm
    exact ⟨fun hx i => hx i (mem_univ i), fun hx i _ => hx i⟩
  have hTor : forwardRegionalEnergy P T = ENNReal.ofReal (‖g‖ ^ 2) := by
    rw [hTile, forwardRegionalEnergy_normSq T₀ _ (torusForward_readback (inv_pos.mpr hL) T₀
      Subset.rfl K b),
      scaledApertureRestriction_central_norm]
  have hInside : forwardRegionalEnergy P H = ENNReal.ofReal (‖j g‖ ^ 2) :=
    forwardRegionalEnergy_normSq H (j g) (torusForward_readback (inv_pos.mpr hL) H inside K b)
  have hTLeak : forwardRegionalEnergy P (T \ H) ≤ ENNReal.ofReal q * forwardRegionalEnergy P T :=
    by
    have hInT : H ⊆ T := hTile.symm ▸ inside
    have hUnion : (T \ H) ∪ H = T := sdiff_union_of_subset hInT
    have hsplit : forwardRegionalEnergy P (T \ H) + forwardRegionalEnergy P H =
        forwardRegionalEnergy P T := by
      unfold forwardRegionalEnergy
      rw [← lintegral_union hH disjoint_sdiff_left, hUnion]
    rw [hTor, ← ENNReal.ofReal_mul hq0]
    apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (‖j g‖ ^ 2)) ENNReal.ofReal_ne_top).mp
    rw [← hInside, hsplit, hInside, hTor, ← ENNReal.ofReal_add (mul_nonneg hq0 (sq_nonneg _))
      (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change ‖g‖ ^ 2 - ‖j g‖ ^ 2 ≤ q * ‖g‖ ^ 2 at sourceLeak
    linarith only [sourceLeak]
  have hOut : forwardRegionalEnergy V Hᶜ = ENNReal.ofReal (‖E V‖ ^ 2) :=
    forwardRegionalEnergy_normSq Hᶜ (E V) (C182TriadOp.restrictL2_rep _ _ _)
  have hLeak := forwardSincSpread_exterior_energy hL ha n hc hEven hInt hMass K b' H hH
    hq0 he0 he win hTLeak
  change forwardRegionalEnergy V Hᶜ ≤ _ at hLeak
  rw [hOut, hTor, ← ENNReal.ofReal_mul (add_nonneg hq0 (sq_nonneg e))] at hLeak
  have ext : ‖E V‖ ^ 2 ≤ (q + e ^ 2) * ‖g‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (add_nonneg hq0 (sq_nonneg e)) (sq_nonneg _))).mp
      hLeak
  have hFull : forwardRegionalEnergy V univ = ENNReal.ofReal (‖V‖ ^ 2) := by
    unfold forwardRegionalEnergy
    rw [Measure.restrict_univ]
    have hI : Integrable (fun x => ‖V x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable V)).mp (Lp.memLp V)
    simp_rw [← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ => sq_nonneg
      _),
      ← C182TriadOp.normSq_of_rep V Filter.EventuallyEq.rfl]
  have hCut : ENNReal.ofReal ((1 - e) ^ 2) * forwardRegionalEnergy P H ≤ forwardRegionalEnergy V
    H := by
    unfold forwardRegionalEnergy
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (forwardSincSpread_spatial L L⁻¹ ha n c K b'),
      ae_restrict_mem hH] with x hRep hx
    rw [← ENNReal.ofReal_pow (norm_nonneg (P x)) 2,
      ← ENNReal.ofReal_pow (norm_nonneg (V x)) 2, ← ENNReal.ofReal_mul (sq_nonneg (1 - e))]
    apply ENNReal.ofReal_le_ofReal
    change V x = W x * P x at hRep
    rw [hRep, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (sub_nonneg.mpr he) (norm_nonneg _)).mpr (win x hx)) (sq_nonneg _)
  have hInsideV : forwardRegionalEnergy V H ≤ forwardRegionalEnergy V univ :=
    lintegral_mono' (Measure.restrict_mono_set volume (subset_univ _)) (fun _ => le_rfl)
  have hNormBridge : (1 - e) ^ 2 * ‖j g‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    have heq := hCut.trans hInsideV
    rw [hInside, hFull, ← ENNReal.ofReal_mul (sq_nonneg (1 - e))] at heq
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp heq
  have hJLower : 3 / 4 * ‖g‖ ^ 2 ≤ ‖j g‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hq1 (sq_nonneg ‖g‖)
    change ‖g‖ ^ 2 - ‖j g‖ ^ 2 ≤ q * ‖g‖ ^ 2 at sourceLeak
    linarith only [h, sourceLeak]
  have hELower : (9 / 25 : ℝ) ≤ (1 - e) ^ 2 := by nlinarith only [he1, sq_nonneg (2 / 5 - e)]
  have hLower : ‖g‖ ^ 2 / 4 ≤ ‖V‖ ^ 2 := by
    have hp := mul_le_mul_of_nonneg_right hELower (sq_nonneg ‖j g‖)
    have hk := mul_le_mul_of_nonneg_left hJLower (by norm_num : 0 ≤ (9 / 25 : ℝ))
    linarith only [hp, hk, hNormBridge, sq_nonneg ‖g‖]
  have freq : ∀ᵐ p ∂volume, p ∉ {p : ForwardSpace d | (2 * Real.pi) • p ∈ F} →
      (𝓕 V : PhysicalL2 d) p = 0 := by
    filter_upwards [forwardSincSpread_frequency L L⁻¹ a n c K b'] with p hP hNot
    change (𝓕 V : PhysicalL2 d) p = _ at hP
    rw [hP]
    by_contra hz
    exact hNot (forwardSpreadDensity_angularSupport L L⁻¹ n c K b' Fminus F δ hRadius hBand hPad
      hz)
  have fFloor : Real.exp (-C * R) * ‖V‖ ^ 2 ≤ ‖E V‖ ^ 2 :=
    C182LargeR.finite_shift_exponential_floor hd hM hA hR hFreq hBound hH V freq
  have sourceFloor : Real.exp (-C * R) / 4 * ‖g‖ ^ 2 ≤ (q + e ^ 2) * ‖g‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hLower (Real.exp_nonneg (-C * R))
    have h₁ : Real.exp (-C * R) / 4 * ‖g‖ ^ 2 ≤ Real.exp (-C * R) * ‖V‖ ^ 2 := by
      nlinarith only [h]
    exact h₁.trans (fFloor.trans ext)
  have hext : ‖E V‖ ^ 2 ≤ (8 * q) * ‖V‖ ^ 2 := by
    by_cases hZero : ‖g‖ = 0
    · have hz : ‖E V‖ ^ 2 ≤ 0 := by
        simpa only [hZero, zero_pow (by decide : 2 ≠ 0), mul_zero] using ext
      exact hz.trans (mul_nonneg (mul_nonneg (by norm_num) hq0) (sq_nonneg _))
    · have hpos := sq_pos_of_ne_zero hZero
      have h := le_of_mul_le_mul_right sourceFloor hpos
      have heq : e ^ 2 ≤ q := by linarith only [h, heSq]
      have h₁ := mul_le_mul_of_nonneg_right (show q + e ^ 2 ≤ 2 * q by linarith only [heq])
        (sq_nonneg ‖g‖)
      have h₂ := mul_le_mul_of_nonneg_left hLower (mul_nonneg (by norm_num : 0 ≤ (8 : ℝ)) hq0)
      nlinarith only [ext, h₁, h₂]
  have hEq : E V = LpToLpRestrictCLM (ForwardSpace d) ℂ ℂ volume 2 Hᶜ V := by
    apply Lp.ext
    exact (C182TriadOp.restrictL2_rep _ _ _).trans (LpToLpRestrictCLM_coeFn ℂ Hᶜ V).symm
  refine ⟨hLower, ?_⟩
  rw [physicalPlane_aperture_sq_split H hH V, ← hEq]
  exact hext

end C181Broader
