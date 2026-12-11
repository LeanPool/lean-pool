/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ForwardTransfer
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eq10 Band Maps -/

public section
noncomputable section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped ENNReal FourierTransform

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the finite band maps. -/
local instance bandMapHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private def eq10PlaneExterior {d : ℕ} (F : Set (PhysicalSpace d)) :
    PhysicalL2 d →L[ℂ] Lp ℂ 2
      (volume.restrict {p : PhysicalSpace d | (2 * Real.pi) • p ∉ F}) :=
  (LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2
    {p : PhysicalSpace d | (2 * Real.pi) • p ∉ F}).comp
    (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).toLinearIsometry.toContinuousLinearMap

/-- The paper's plane space, with angular band F and cycle-frequency Fourier transform. -/
def eq10PlaneBand {d : ℕ} (F : Set (PhysicalSpace d)) : Submodule ℂ (PhysicalL2 d) :=
  (eq10PlaneExterior F).ker

instance {d : ℕ} (F : Set (PhysicalSpace d)) : CompleteSpace (eq10PlaneBand F) :=
  (eq10PlaneExterior F).isClosed_ker.completeSpace_coe

theorem eq10PlaneBand_iff {d : ℕ} {F : Set (PhysicalSpace d)} (hF : MeasurableSet F)
    (v : PhysicalL2 d) : v ∈ eq10PlaneBand F ↔ ∀ᵐ p ∂volume,
      (2 * Real.pi) • p ∉ F → Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ v p = 0 := by
  let O : Set (PhysicalSpace d) := {p | (2 * Real.pi) • p ∉ F}
  have hO : MeasurableSet O := hF.compl.preimage
    (continuous_const_smul (2 * Real.pi : ℝ)).measurable
  let u := Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ v
  let R := LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 O
  have he : ⇑(R u) =ᵐ[volume.restrict O] u :=
    LpToLpRestrictCLM_coeFn ℂ O u
  have hz : ⇑(0 : Lp ℂ 2 (volume.restrict O)) =ᵐ[volume.restrict O] 0 :=
    Lp.coeFn_zero ℂ 2 _
  change R u = 0 ↔ ∀ᵐ p ∂volume, p ∈ O → u p = 0
  rw [← ae_restrict_iff' hO]
  exact ⟨fun h => he.symm.trans ((Lp.ext_iff.mp h).trans hz),
    fun h => Lp.ext (he.trans (Filter.EventuallyEq.trans h hz.symm))⟩

private def eq10TorusCoeff {d : ℕ} (k : Fin d → ℤ) : UnitCellL2 d →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : Fin d → ℤ => ℂ) 2 k).comp
    (UnitAddTorus.mFourierBasis.repr.toLinearIsometry.toContinuousLinearMap)

private theorem eq10TorusCoeff_apply {d : ℕ} (k : Fin d → ℤ) (v : UnitCellL2 d) :
    eq10TorusCoeff k v = UnitAddTorus.mFourierCoeff v k :=
  UnitAddTorus.mFourierBasis_repr v k

/-- The actual finite torus band, with precisely the normalized Haar Fourier modes in K. -/
def eq10TorusBand {d : ℕ} (K : Finset (Fin d → ℤ)) : Submodule ℂ (UnitCellL2 d) :=
  ⨅ k : {k // k ∉ K}, (eq10TorusCoeff k.1).ker

theorem eq10TorusBand_iff {d : ℕ} (K : Finset (Fin d → ℤ)) (v : UnitCellL2 d) :
    v ∈ eq10TorusBand K ↔ ∀ k ∉ K, UnitAddTorus.mFourierCoeff v k = 0 := by
  rw [eq10TorusBand, Submodule.mem_iInf]
  constructor
  · intro hv k hk
    have hz : eq10TorusCoeff k v = 0 := hv ⟨k, hk⟩
    exact (eq10TorusCoeff_apply k v).symm.trans hz
  · intro hv k
    exact (eq10TorusCoeff_apply k.1 v).trans (hv k.1 k.2)

instance {d : ℕ} (K : Finset (Fin d → ℤ)) : CompleteSpace (eq10TorusBand K) := by
  have h : IsClosed (eq10TorusBand K : Set (UnitCellL2 d)) := by
    have hSet : (eq10TorusBand K : Set (UnitCellL2 d)) =
        ⋂ k : {k // k ∉ K}, ((eq10TorusCoeff k.1).ker : Set (UnitCellL2 d)) := by
      exact Submodule.coe_iInf _
    rw [hSet]
    exact isClosed_iInter (fun k => (eq10TorusCoeff k.1).isClosed_ker)
  exact h.completeSpace_coe

theorem eq10TorusBand_source {d : ℕ} {K : Finset (Fin d → ℤ)} (v : eq10TorusBand K) :
    forwardTorusSource K (UnitAddTorus.mFourierCoeff (v : UnitCellL2 d)) = v := by
  have h0 : ∀ k ∉ K, UnitAddTorus.mFourierCoeff (v : UnitCellL2 d) k •
      UnitAddTorus.mFourierLp 2 k = 0 := by
    intro k hk
    rw [(eq10TorusBand_iff K v).mp v.property k hk, zero_smul]
  have hFin : HasSum (fun k => UnitAddTorus.mFourierCoeff (v : UnitCellL2 d) k •
      UnitAddTorus.mFourierLp 2 k)
      (∑ k ∈ K, UnitAddTorus.mFourierCoeff (v : UnitCellL2 d) k • UnitAddTorus.mFourierLp 2 k) :=
    hasSum_sum_of_ne_finset_zero h0
  exact (by simpa only [forwardTorusSource, UnitAddTorus.coe_mFourierBasis] using
    hFin.unique (UnitAddTorus.hasSum_mFourier_series_L2 (v : UnitCellL2 d)))

/-- Aperture map G on the physical band; all norms are measured on the actual H. -/
@[expose] def eq10PlaneInside {d : ℕ} (F H : Set (PhysicalSpace d)) :
    eq10PlaneBand F →L[ℂ] Lp ℂ 2 (volume.restrict H) :=
  (LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 H).comp (eq10PlaneBand F).subtypeL

/-- Torus aperture map j on the finite band rescaled to the same physical H. -/
@[expose] def eq10TorusInside {d : ℕ} {h : ℝ} (hh : 0 < h) (K : Finset (Fin d → ℤ))
    (H : Set (PhysicalSpace d)) (inside : H ⊆ centralSpatialCell hh) :
    eq10TorusBand K →L[ℂ] Lp ℂ 2 (volume.restrict H) :=
  (scaledApertureRestriction hh H inside).comp (eq10TorusBand K).subtypeL

/-- Cardinal cell averaging from the plane F to the padded finite torus band.
The angular half-mesh inclusion enters through `hPad`. -/
def eq10ReverseBand {d : ℕ} {h : ℝ} (hh : 0 < h)
    (F Fplus : Set (PhysicalSpace d)) (hF : MeasurableSet F) (K : Finset (Fin d → ℤ))
    (hK : ∀ k, k ∈ K ↔ (2 * Real.pi) • forwardCycleMode h k ∈ Fplus)
    (hPad : ∀ p : PhysicalSpace d, (2 * Real.pi) • p ∈ F →
      ∀ v : PhysicalSpace d, (∀ i, |v.ofLp i| ≤ Real.pi * h) → (2 * Real.pi) • p + v ∈ Fplus) :
    eq10PlaneBand F →L[ℂ] eq10TorusBand K :=
  ((reverseCellAverage hh).comp (eq10PlaneBand F).subtypeL).codRestrict (eq10TorusBand K) (by
    intro v
    apply (eq10TorusBand_iff K _).mpr
    intro k hk
    apply reverseCellAverage_coeff_zero_outside_padding hh
      {p : PhysicalSpace d | (2 * Real.pi) • p ∈ F} (v : PhysicalL2 d)
      ((eq10PlaneBand_iff hF (v : PhysicalL2 d)).mp v.property) k
    rintro ⟨p, hp, hCell⟩
    let u := forwardCycleMode h k
    have hBound (i : Fin d) : |((2 * Real.pi) • (u - p)).ofLp i| ≤ Real.pi * h := by
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
        u, forwardCycleMode]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        show (k i : ℝ) * h - p.ofLp i = -(p.ofLp i - (k i : ℝ) * h) by ring, abs_neg]
      have hh' := mul_le_mul_of_nonneg_left (hCell i) (by positivity : 0 ≤ 2 * Real.pi)
      nlinarith only [hh']
    have hin := hPad p hp ((2 * Real.pi) • (u - p)) hBound
    rw [← smul_add, show p + (u - p) = u by abel] at hin
    exact hk ((hK k).mpr hin))

private def eq10ForwardAmbient {d : ℕ}
    (L h a : ℝ) (n : ℕ) (c : ℝ) (K : Finset (Fin d → ℤ)) : UnitCellL2 d →L[ℂ] PhysicalL2 d :=
  ∑ k ∈ K, (eq10TorusCoeff k).smulRight
    (forwardSincSpread L h a n c {k} (fun _ => (Real.sqrt (h ^ d) : ℂ)))

private theorem eq10ForwardAmbient_apply {d : ℕ}
    (L h : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ) (c : ℝ) (K : Finset (Fin d → ℤ)) (v : UnitCellL2 d) :
    eq10ForwardAmbient L h a n c K v =
      forwardSincSpread L h a n c K (physicalForwardCoefficients h (UnitAddTorus.mFourierCoeff
        v)) := by
  simp only [eq10ForwardAmbient, sum_apply, smulRight_apply, eq10TorusCoeff_apply]
  apply Lp.ext
  refine (Lp.coeFn_fun_finsetSum K _).trans ?_
  have each (k : Fin d → ℤ) :
      ⇑(UnitAddTorus.mFourierCoeff v k •
        forwardSincSpread L h a n c {k} (fun _ => (Real.sqrt (h ^ d) : ℂ))) =ᵐ[volume]
      fun x => forwardSincWindow (d := d) L a n c x *
        (physicalForwardCoefficients h (UnitAddTorus.mFourierCoeff v) k *
          UnitAddTorus.mFourier k (fun i => ((h * x.ofLp i : ℝ) : UnitAddCircle))) := by
    filter_upwards [Lp.coeFn_smul (UnitAddTorus.mFourierCoeff v k)
        (forwardSincSpread L h a n c {k} (fun _ => (Real.sqrt (h ^ d) : ℂ))),
      forwardSincSpread_spatial L h ha n c {k} (fun _ => (Real.sqrt (h ^ d) : ℂ))]
      with x hx hy
    rw [hx, Pi.smul_apply, smul_eq_mul, hy, forwardTorusPolynomial, Finset.sum_singleton]
    change _ = _ * (((Real.sqrt (h ^ d) : ℂ) * UnitAddTorus.mFourierCoeff v k) * _)
    ring
  have hs := eventuallyEq_sum (fun k _ => each k) (s := K)
  filter_upwards [hs, forwardSincSpread_spatial L h ha n c K
      (physicalForwardCoefficients h (UnitAddTorus.mFourierCoeff v))] with x hx hy
  rw [hy, forwardTorusPolynomial, Finset.mul_sum]
  simpa only [Finset.sum_apply] using hx

/-- The actual finite spread on the shrunk torus band, tested in the plane F band.
The window parameters in Eq. (10) are substituted at the caller, not separately chosen here. -/
def eq10ForwardBand {d : ℕ}
    (L h : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ) (c : ℝ) (K : Finset (Fin d → ℤ))
    (Fminus F : Set (PhysicalSpace d)) (hF : MeasurableSet F) (δ : ℝ)
    (hrad : 2 * Real.pi * ((n + 1 : ℝ) * a) ≤ δ)
    (hband : ∀ k ∈ K, (2 * Real.pi) • forwardCycleMode h k ∈ Fminus)
    (hpad : ∀ u ∈ Fminus, ∀ v : PhysicalSpace d, (∀ i, |v.ofLp i| ≤ δ) → u + v ∈ F) :
    eq10TorusBand K →L[ℂ] eq10PlaneBand F :=
  ((eq10ForwardAmbient L h a n c K).comp (eq10TorusBand K).subtypeL).codRestrict (eq10PlaneBand F)
    (by
      intro f
      apply (eq10PlaneBand_iff hF _).mpr
      change ∀ᵐ p ∂volume, (2 * Real.pi) • p ∉ F →
        Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ (eq10ForwardAmbient L h a n c K f) p = 0
      rw [eq10ForwardAmbient_apply L h ha n c K]
      filter_upwards [forwardSincSpread_frequency L h a n c K
        (physicalForwardCoefficients h (UnitAddTorus.mFourierCoeff (f : UnitCellL2 d)))] with p hp
      intro hOutside
      rw [hp]
      by_contra hNonzero
      exact hOutside (forwardSpreadDensity_angularSupport L h n c K
        (physicalForwardCoefficients h (UnitAddTorus.mFourierCoeff (f : UnitCellL2 d)))
        Fminus F δ hrad hband hpad hNonzero))

/-- The bona fide band-space map with the printed cutoff and normalization. -/
def eq10PrintedForwardBand {d : ℕ} {L : ℝ} (hL : 0 < L) (δ : ℝ)
    (hδ : 1 ≤ δ * L / 64) (K : Finset (Fin d → ℤ))
    (Fminus F : Set (PhysicalSpace d)) (hF : MeasurableSet F)
    (hband : ∀ k ∈ K, (2 * Real.pi) • forwardCycleMode L⁻¹ k ∈ Fminus)
    (hpad : ∀ u ∈ Fminus, ∀ v : PhysicalSpace d, (∀ i, |v.ofLp i| ≤ δ) → u + v ∈ F) :
    eq10TorusBand K →L[ℂ] eq10PlaneBand F :=
  let β := 32 / L
  let m := ⌊δ * L / 64⌋₊
  let _a := β / (2 * Real.pi)
  let n := 2 * m - 1
  let c := printSincNormalizer β m
  let geom := forwardPrintedWindow_geometry (d := d) hL δ hδ
  eq10ForwardBand L L⁻¹ geom.1 n c K Fminus F hF δ geom.2.2.2.2.2.1 hband hpad

/-- The physical C=8 comparison is now in the exact source and target Hilbert
spaces and on the actual printed transfer, with no assumption of a band-space map. -/
theorem eq10PrintedForwardBand_leakage {d : ℕ} (hd : 0 < d)
    {L R δ κ M A : ℝ} (hL : 0 < L) (hR : 1 ≤ R) (hδ : 1 ≤ δ * L / 64)
    (hM : 1 ≤ M) (hA : 0 ≤ A)
    (hScale : δ * L = 2 * Real.pi * κ * R)
    (hC : C182LargeR.shiftRate M A + Real.log (8 * ((64 / Real.pi) * (d : ℝ)) ^ 2) ≤
      (Real.pi * Real.log 4) * κ / 16)
    (K : Finset (Fin d → ℤ))
    (H : Set (PhysicalSpace d)) (hH : MeasurableSet H) (hBound : ∀ x ∈ H, ‖x‖ ≤ A * R)
    (hCell : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL))
    (Fminus F : Set (PhysicalSpace d)) (hF : MeasurableSet F)
    (hband : ∀ k ∈ K, (2 * Real.pi) • forwardCycleMode L⁻¹ k ∈ Fminus)
    (hpad : ∀ u ∈ Fminus, ∀ v : PhysicalSpace d, (∀ i, |v.ofLp i| ≤ δ) → u + v ∈ F)
    (hFreq : ∀ p : PhysicalSpace d, (2 * Real.pi) • p ∈ F → ‖p‖ ≤ M)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 4) (v : eq10TorusBand K)
    (sourceLeak : ‖v‖ ^ 2 - ‖eq10TorusInside (inv_pos.mpr hL) K H inside v‖ ^ 2 ≤ q * ‖v‖ ^ 2) :
    let S := eq10PrintedForwardBand hL δ hδ K Fminus F hF hband hpad v
    ‖v‖ ^ 2 / 4 ≤ ‖S‖ ^ 2 ∧ ‖S‖ ^ 2 - ‖eq10PlaneInside F H S‖ ^ 2 ≤ (8 * q) * ‖S‖ ^ 2 := by
  let b := UnitAddTorus.mFourierCoeff (v : UnitCellL2 d)
  let β := 32 / L
  let m := ⌊δ * L / 64⌋₊
  let a := β / (2 * Real.pi)
  let n := 2 * m - 1
  let c := printSincNormalizer β m
  have ha : 0 < a := (forwardPrintedWindow_geometry (d := d) hL δ hδ).1
  have hv : forwardTorusSource K b = (v : UnitCellL2 d) := eq10TorusBand_source v
  have hv' : ‖forwardTorusSource K b‖ ^ 2 -
      ‖scaledApertureRestriction (inv_pos.mpr hL) H inside (forwardTorusSource K b)‖ ^ 2 ≤
      q * ‖forwardTorusSource K b‖ ^ 2 := by
    rw [hv]
    exact sourceLeak
  have bound := forwardSincTransfer_leakage hd hL hR hδ hM hA hScale hC K b H hH hBound hCell
    inside Fminus F hband hpad hFreq hq0 hq1 hv'
  change ‖forwardTorusSource K b‖ ^ 2 / 4 ≤
      ‖forwardSincSpread L L⁻¹ a n c K (physicalForwardCoefficients L⁻¹ b)‖ ^ 2 ∧
      ‖forwardSincSpread L L⁻¹ a n c K (physicalForwardCoefficients L⁻¹ b)‖ ^ 2 -
        ‖LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 H
          (forwardSincSpread L L⁻¹ a n c K (physicalForwardCoefficients L⁻¹ b))‖ ^ 2 ≤
      (8 * q) * ‖forwardSincSpread L L⁻¹ a n c K (physicalForwardCoefficients L⁻¹ b)‖ ^ 2 at bound
  rw [hv, ← eq10ForwardAmbient_apply L L⁻¹ ha n c K] at bound
  exact bound

/-- The physical C=4 comparison on the actual cardinal plane-to-torus map,
restricted to the expanded torus band with the printed angular padding. -/
theorem eq10ReverseBand_leakage {d : ℕ} {h : ℝ} (hh : 0 < h)
    (F Fplus : Set (PhysicalSpace d)) (hF : MeasurableSet F) (K : Finset (Fin d → ℤ))
    (hK : ∀ k, k ∈ K ↔ (2 * Real.pi) • forwardCycleMode h k ∈ Fplus)
    (hPad : ∀ p : PhysicalSpace d, (2 * Real.pi) • p ∈ F →
      ∀ v : PhysicalSpace d, (∀ i, |v.ofLp i| ≤ Real.pi * h) → (2 * Real.pi) • p + v ∈ Fplus)
    (H : Set (PhysicalSpace d)) (hH : MeasurableSet H) (inside : H ⊆ centralSpatialCell hh)
    (window : ∀ x ∈ H, Real.sqrt 3 / 2 ≤ ∏ i, Real.sinc (Real.pi * h * x.ofLp i))
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 4) (v : eq10PlaneBand F)
    (sourceLeak : ‖v‖ ^ 2 - ‖eq10PlaneInside F H v‖ ^ 2 ≤ q * ‖v‖ ^ 2) :
    let D := eq10ReverseBand hh F Fplus hF K hK hPad v
    ‖v‖ ^ 2 / 4 ≤ ‖D‖ ^ 2 ∧ ‖D‖ ^ 2 - ‖eq10TorusInside hh K H inside D‖ ^ 2 ≤ (4 * q) * ‖D‖ ^ 2 :=
  reverseCellAverage_leakage hh H hH inside window hq0 hq1 (v : PhysicalL2 d) sourceLeak


open scoped InnerProductSpace ComplexConjugate

/-- The actual normalized Laurent mode as a vector of the retained finite band. -/
def eq10TorusLaurentMode {d : ℕ} (K : Finset (Fin d → ℤ)) (k : K) :
    eq10TorusBand K :=
  ⟨UnitAddTorus.mFourierBasis k.val, (eq10TorusBand_iff K _).mpr (by
    intro j hj
    have hjk : j ≠ k.val := fun e => hj (e.symm ▸ k.property)
    rw [← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_apply_apply]
    exact UnitAddTorus.mFourierBasis.orthonormal.inner_eq_zero hjk)⟩

/-- The literal character-integral matrix is the Gram of the same physical
finite-band aperture map G in Eq. (10), not a parallel torus model. -/
theorem eq10TorusInside_laurent_gram_entry {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (hH : MeasurableSet H)
    (inside : H ⊆ centralSpatialCell hh) (K : Finset (Fin d → ℤ)) (k l : K) :
    let G := eq10TorusInside hh K H inside
    inner ℂ (eq10TorusLaurentMode K k)
      ((ContinuousLinearMap.adjoint G) (G (eq10TorusLaurentMode K l))) =
      ∫ t in fixedCellAngularWindow hh H,
        conj (UnitAddTorus.mFourier k.val t) * UnitAddTorus.mFourier l.val t := by
  dsimp only
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ
    (scaledApertureRestriction hh H inside (UnitAddTorus.mFourierBasis k.val))
    (scaledApertureRestriction hh H inside (UnitAddTorus.mFourierBasis l.val)) = _
  rw [UnitAddTorus.coe_mFourierBasis]
  exact scaledApertureRestriction_character_gram hh H hH inside k.val l.val

end C181Broader
