/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ApertureSpectrum
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10SpatialDeterminant
public import LeanPool.FermiWindowDepletion.C182Pair.HilbertDet
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eq10 Fixed Body -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- The actual discounted action as the common limit of every aperture-space
Hilbert-basis determinant compression, not a chosen spectral number. -/
def IsEq10SpatialAction {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : E →L[ℂ] Y) (z a : ℝ) : Prop :=
  ∀ {J : Type} [DecidableEq J] (b : HilbertBasis J ℂ Y),
    Tendsto (fun t : Finset J =>
      -Real.log ((C182Fredholm.compression (eq10SpatialDiscount G z) b t).det.re)) atTop (𝓝 a)

private theorem eq10GramFromTrace {E Y : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : E →L[ℂ] Y) {B : ℝ} (gap : ‖G‖ < 1)
    (budget : ∀ {I : Type} (v : I → E), Orthonormal ℂ v →
      ∀ t : Finset I, ∑ i ∈ t, ‖G (v i)‖ ^ 2 ≤ B) :
    ∃ (I : Type) (b : HilbertBasis I ℂ E) (ls : I → ℝ) (ε : ℝ), 0 < ε ∧
      (∀ i, (G.adjoint ∘L G) (b i) = (ls i : ℂ) • b i) ∧
      (∀ i, 0 ≤ ls i) ∧ (∀ i, ε ≤ 1-ls i) ∧ Summable ls ∧ (∑' i, ls i) ≤ B := by
  classical
  obtain ⟨J, u, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := E)
  obtain ⟨I, b, ls, eig, range, hs, hB, _, _⟩ := C182Pair.hilbert_schur_factor G u gap budget
  let ε := 1 - ‖G‖ ^ 2
  have hε : 0 < ε := by
    dsimp only [ε]
    nlinarith only [mul_pos (sub_pos.mpr gap) (show 0 < 1 + ‖G‖ by positivity)]
  exact ⟨I, b, ls, ε, hε, eig, (fun i => (range i).1),
    (fun i => sub_le_sub_left (range i).2 1), hs, hB⟩

-- Use the default heartbeat budget.
/-- The two literal fixed-body inequalities (the printed spatial determinant
comparison) on the exact three bands and physical aperture. The pointwise
padding inequalities express precisely the printed convex-body inclusions.
No concentration spectra, trace estimates or determinant actions are inputs. -/
theorem eq10_fixed_body_aperture_action {d : ℕ} (hd : 0 < d)
    {L R δ κ M Amax : ℝ} (hL : 0 < L) (hR : 1 ≤ R) (hδ : 1 ≤ δ * L / 64)
    (hM : 1 ≤ M) (hAmax : 0 ≤ Amax)
    (hScale : δ * L = 2 * Real.pi * κ * R)
    (hRate : C182LargeR.shiftRate M Amax + Real.log (8 * ((64 / Real.pi) * (d : ℝ)) ^ 2) ≤
      (Real.pi * Real.log 4) * κ / 16)
    (Fminus F Fplus H : Set (PhysicalSpace d))
    (hF : MeasurableSet F) (hH : MeasurableSet H)
    (fF : volume (eq10CycleBand F) ≠ ⊤) (fH : volume H ≠ ⊤)
    (hFreq : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hBound : ∀ x ∈ H, ‖x‖ ≤ Amax * R)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL))
    (hWindow : ∀ x ∈ H, Real.sqrt 3 / 2 ≤ ∏ i, Real.sinc (Real.pi * L⁻¹ * x.ofLp i))
    (Km Kp : Finset (Fin d → ℤ))
    (hm : ∀ k, k ∈ Km ↔ (2 * Real.pi) • forwardCycleMode L⁻¹ k ∈ Fminus)
    (hp : ∀ k, k ∈ Kp ↔ (2 * Real.pi) • forwardCycleMode L⁻¹ k ∈ Fplus)
    (hPadM : ∀ w ∈ Fminus, ∀ x : PhysicalSpace d, (∀ i, |x.ofLp i| ≤ δ) → w + x ∈ F)
    (hPadP : ∀ w ∈ F, ∀ x : PhysicalSpace d, (∀ i, |x.ofLp i| ≤ Real.pi * L⁻¹) → w + x ∈ Fplus)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    let P := eq10PlaneInside F H
    let Tm := eq10TorusInside (inv_pos.mpr hL) Km H inside
    let Tp := eq10TorusInside (inv_pos.mpr hL) Kp H inside
    ∃ (hmAct pAct hpAct : ℝ), IsEq10SpatialAction Tm z hmAct ∧ IsEq10SpatialAction P z pAct ∧
      IsEq10SpatialAction Tp z hpAct ∧
      hmAct - ((8 : ℝ) / 7) * Real.log 8 * (volume.real H * (Km.card : ℝ) / L ^ d) ≤ pAct ∧
      pAct ≤ hpAct + ((4 : ℝ) / 3) * Real.log 4 *
        (volume.real H * volume.real F / (2 * Real.pi) ^ d) := by
  classical
  let hh := inv_pos.mpr hL
  let P := eq10PlaneInside F H
  let Tm := eq10TorusInside hh Km H inside
  let Tp := eq10TorusInside hh Kp H inside
  have gapP : ‖P‖ < 1 := eq10PlaneInside_norm_lt_one hd hF hH hM hAmax hR hFreq hBound
  have gapM : ‖Tm‖ < 1 := eq10TorusInside_norm_lt_one hd hL Km H hH hSmall inside
  have gapT : ‖Tp‖ < 1 := eq10TorusInside_norm_lt_one hd hL Kp H hH hSmall inside
  obtain ⟨IP, bP, lP, εP, εPpos, eP, nP, fP, sP, trP⟩ := eq10GramFromTrace P gapP
    (fun v hv u => eq10PlaneInside_traceBudget hF fF fH v hv u)
  obtain ⟨IM, bM, lM, εM, εMpos, eM, nM, fM, sM, trM⟩ := eq10GramFromTrace Tm gapM
    (fun v hv u => eq10TorusInside_traceBudget hL Km H fH inside v hv u)
  obtain ⟨IT, bT, lT, εT, εTpos, eT, nT, fT, sT, _⟩ := eq10GramFromTrace Tp gapT
    (fun v hv u => eq10TorusInside_traceBudget hL Kp H fH inside v hv u)
  let Sm := eq10PrintedForwardBand hL δ hδ Km Fminus F hF (fun k hk => (hm k).mp hk) hPadM
  let Dp := eq10ReverseBand hh F Fplus hF Kp hp (fun p hp => hPadP _ hp)
  have hfwd := eq10_aperture_action_comparison Tm P Sm (by norm_num : (4 : ℝ) ≤ 8) hz hz'
    bM bP lM lP eM eP nM nP εMpos εPpos fM fP sM sP trM
    (eq10PrintedForwardBand_leakage hd hL hR hδ hM hAmax hScale hRate Km H hH hBound hSmall
      inside Fminus F hF (fun k hk => (hm k).mp hk) hPadM hFreq)
  have hrev := eq10_aperture_action_comparison P Tp Dp (le_refl (4 : ℝ)) hz hz'
    bP bT lP lT eP eT nP nT εPpos εTpos fP fT sP sT trP
    (eq10ReverseBand_leakage hh F Fplus hF Kp hp (fun p hp => hPadP _ hp) H hH inside hWindow)
  have c8 : Real.log 8 / (1-1 / (8 : ℝ)) = ((8 : ℝ) / 7) * Real.log 8 := by ring
  have c4 : Real.log 4 / (1-1 / (4 : ℝ)) = ((4 : ℝ) / 3) * Real.log 4 := by ring
  refine ⟨∑' i, eq10ModeAction z (lM i), ∑' i, eq10ModeAction z (lP i), ∑' i, eq10ModeAction z
    (lT i),
    (by intro J _ u; exact eq10_spatial_determinant_action Tm bM lM eM εMpos hz hz' nM fM sM u),
    (by intro J _ u; exact eq10_spatial_determinant_action P bP lP eP εPpos hz hz' nP fP sP u),
    (by
      intro J _ u
      exact eq10_spatial_determinant_action Tp bT lT eT εTpos hz hz' nT fT sT u), ?_, ?_⟩
  · rw [c8] at hfwd
    exact sub_le_iff_le_add.mpr hfwd
  · rwa [c4] at hrev


private theorem eq10BoxNorm {d : ℕ} (x : PhysicalSpace d) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ i, |x.ofLp i| ≤ r) : ‖x‖ ≤ Real.sqrt (d : ℝ) * r := by
  apply (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ => by
      change ‖x.ofLp i‖ ^ 2 ≤ r ^ 2
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
    _ = _ := by simp [nsmul_eq_mul]

private theorem eq10HomothetyPadding {d : ℕ} {F : Set (PhysicalSpace d)}
    (hc : Convex ℝ F) {ρ σ α δ τ : ℝ}
    (hBall : Metric.closedBall (0 : PhysicalSpace d) ρ ⊆ F)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hα : 0 < α)
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hFwd : Real.sqrt (d : ℝ) * δ ≤ σ * ρ)
    (hRev : Real.sqrt (d : ℝ) * τ ≤ α * ρ) :
    (∀ u ∈ (1 - σ) • F, ∀ v : PhysicalSpace d, (∀ i, |v.ofLp i| ≤ δ) → u + v ∈ F) ∧
    (∀ u ∈ F, ∀ v : PhysicalSpace d, (∀ i, |v.ofLp i| ≤ τ) → u + v ∈ (1 + α) • F) := by
  have small {a : ℝ} (ha : 0 < a) (v : PhysicalSpace d) (h : ‖v‖ ≤ a * ρ) : a⁻¹ • v ∈ F := by
    apply hBall
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr ha.le)]
    have hv : ‖v‖ / a ≤ ρ := (div_le_iff₀ ha).mpr (by simpa only [mul_comm a] using h)
    rw [div_eq_mul_inv, mul_comm] at hv
    exact hv
  constructor
  · intro u hu v hv
    obtain ⟨w, hw, rfl⟩ := mem_smul_set.mp hu
    have hvF := small hσ v ((eq10BoxNorm v hδ hv).trans hFwd)
    have h := hc hw hvF (sub_nonneg.mpr hσ') hσ.le (by ring : 1-σ + σ=1)
    rwa [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul] at h
  · intro u hu v hv
    have hvF := small hα v ((eq10BoxNorm v hτ hv).trans hRev)
    have h1 : 0 < 1 + α := by linarith only [hα]
    have hSum : (1 + α)⁻¹ + α * (1 + α)⁻¹ = 1 := by field_simp [h1.ne']
    have h := hc hu hvF (inv_nonneg.mpr h1.le) (mul_nonneg hα.le (inv_nonneg.mpr h1.le)) hSum
    rw [smul_smul, show (α * (1 + α)⁻¹) * α⁻¹ = (1 + α)⁻¹ by field_simp [hα.ne', h1.ne'], ←
      smul_add]
      at h
    exact (mem_smul_set_iff_inv_smul_mem₀ h1.ne' _ _).mpr h

private theorem eq10_finite_lattice_modes {d : ℕ} (B : Set (PhysicalSpace d)) (hB : IsCompact B)
    {h : ℝ} (hh : 0 < h) :
    ∃ K : Finset (Fin d → ℤ), ∀ k, k ∈ K ↔ (2 * Real.pi) • forwardCycleMode h k ∈ B := by
  classical
  obtain ⟨M, hM⟩ := hB.isBounded.subset_closedBall (0 : PhysicalSpace d)
  let T := (2 * Real.pi) * h
  have hT : 0 < T := by dsimp only [T]; positivity
  let m : ℤ := ⌈M / T⌉
  let D : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-m) m)
  let K := D.filter fun k => (2 * Real.pi) • forwardCycleMode h k ∈ B
  refine ⟨K, fun k => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hk => ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hk⟩⟩
  have p (i : Fin d) : |(k i : ℝ) * T| ≤ M := by
    have q := (PiLp.norm_apply_le ((2 * Real.pi) • forwardCycleMode h k) i).trans <|
      (by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hM hk)
    change ‖(((2 * Real.pi) • forwardCycleMode h k).ofLp i)‖ ≤ M at q
    simpa only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, forwardCycleMode, Real.norm_eq_abs,
      mul_comm (2 * Real.pi), mul_assoc, T] using q
  have hi := p i
  rw [abs_mul, abs_of_pos hT] at hi
  have hlim : |(k i : ℝ)| ≤ (m : ℝ) := ((le_div_iff₀ hT).2 hi).trans (Int.le_ceil _)
  have hlim' := abs_le.mp hlim
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlim'.1, by exact_mod_cast hlim'.2⟩

-- Use the default heartbeat budget.
/-- Specialization to the manuscript's literal homothetic fixed bodies and
large-n geometry. F has the origin in its interior in the manuscript
normalization. No padding inclusions, spectral gaps, or determinant
limits are assumed. -/
theorem eq10_fixed_convex_body_printed_geometry {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (convF : Convex ℝ F) {ρ : ℝ} (hρ : 0 < ρ)
    (inradius : Metric.closedBall (0 : PhysicalSpace d) ρ ⊆ F) :
    ∃ b > 0, ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s < s₀ → ∀ α : ℝ, 0 < α →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        let L := 2 * Real.pi * (n : ℝ)
        let H := (s * (n : ℝ)) • A
        let Fm := (1 - b * s) • F
        let Fp := (1 + α) • F
        ∃ (hL : 0 < L) (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL))
            (Km Kp : Finset (Fin d → ℤ)),
          (∀ k, k ∈ Km ↔ (2 * Real.pi) • forwardCycleMode L⁻¹ k ∈ Fm) ∧
          (∀ k, k ∈ Kp ↔ (2 * Real.pi) • forwardCycleMode L⁻¹ k ∈ Fp) ∧
          ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
            ∃ (tm p tp : ℝ),
              IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) Km H inside) z tm ∧
              IsEq10SpatialAction (eq10PlaneInside F H) z p ∧
              IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) Kp H inside) z tp ∧
              tm - ((8 : ℝ) / 7) * Real.log 8 * (volume.real H * (Km.card : ℝ) / L^d) ≤ p ∧
              p ≤ tp + ((4 : ℝ) / 3) * Real.log 4 * (volume.real H * volume.real F / (2 *
                Real.pi)^d)
                := by
  classical
  obtain ⟨MA, hMA⟩ := hA.isBounded.subset_closedBall (0 : PhysicalSpace d)
  obtain ⟨MF, hMF⟩ := hF.isBounded.subset_closedBall (0 : PhysicalSpace d)
  have pi₂ : 0 < 2 * Real.pi := by positivity
  let Amax := max 1 MA
  let M := max 1 (MF / (2 * Real.pi))
  have Apos : 0 < Amax := zero_lt_one.trans_le (le_max_left _ _)
  have Abound (x : PhysicalSpace d) (hx : x ∈ A) : ‖x‖ ≤ Amax := by
    have h : ‖x‖ ≤ MA := by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMA hx
    exact h.trans (le_max_right _ _)
  have Fbound (p : PhysicalSpace d) (hp : p ∈ eq10CycleBand F) : ‖p‖ ≤ M := by
    have h : ‖(2 * Real.pi) • p‖ ≤ MF := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMF hp
    rw [norm_smul, Real.norm_of_nonneg pi₂.le] at h
    exact ((le_div_iff₀ pi₂).2 (by linarith only [h])).trans (le_max_right _ _)
  have fF : volume (eq10CycleBand F) ≠ ⊤ := by
    have he : eq10CycleBand F = ((2 * Real.pi)⁻¹ : ℝ) • F := by
      ext p
      change (2 * Real.pi) • p ∈ F ↔ p ∈ ((2 * Real.pi)⁻¹ : ℝ) • F
      rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero pi₂.ne'), inv_inv]
    rw [he]
    exact (hF.smul ((2 * Real.pi)⁻¹ : ℝ)).measure_lt_top.ne
  let rate := C182LargeR.shiftRate M Amax + Real.log (8 * ((64 / Real.pi) * (d : ℝ)) ^ 2)
  let aRate := (Real.pi * Real.log 4) / 16
  have haRate : 0 < aRate := by
    dsimp only [aRate]
    exact div_pos (mul_pos Real.pi_pos (Real.log_pos (by norm_num))) (by norm_num)
  let κ := max (32 / Real.pi) (rate / aRate)
  have hκ : 0 < κ := (div_pos (by norm_num : (0 : ℝ) < 32) Real.pi_pos).trans_le (le_max_left _ _)
  have hRate : rate ≤ (Real.pi * Real.log 4) * κ / 16 := by
    calc
      rate ≤ κ * aRate := (div_le_iff₀ haRate).mp (le_max_right (32 / Real.pi) (rate / aRate))
      _ = _ := by dsimp only [aRate]; ring
  let b := max 1 (Real.sqrt (d : ℝ) * κ / ρ)
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have bρ : Real.sqrt (d : ℝ) * κ ≤ b * ρ := (div_le_iff₀ hρ).mp (le_max_right _ _)
  obtain ⟨sRev, hsRev, hRev⟩ := reverseCellAverage_smallCell_geometry A Apos Abound
  let s₀ := min sRev (min (1 / (2 * b)) (Real.pi / (4 * Amax)))
  have hs₀ : 0 < s₀ := lt_min hsRev (lt_min (by positivity) (by positivity))
  refine ⟨b, hb, s₀, hs₀, fun s hs hsSmall α hα => ?_⟩
  have ssRev : s < sRev := hsSmall.trans_le (min_le_left _ _)
  have sb : s < 1 / (2 * b) := hsSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have sA : s < Real.pi / (4 * Amax) := hsSmall.trans_le ((min_le_right _ _).trans (min_le_right
    _ _))
  have hσ : 0 < b * s := mul_pos hb hs
  have hσ1 : b * s ≤ 1 := by
    have h := (lt_div_iff₀ (show 0 < 2 * b by positivity)).mp sb
    linarith only [h]
  let aN := max (1 / s) (Real.sqrt (d : ℝ) / (2 * α * ρ))
  let N := max 1 ⌈aN⌉₊
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : 0 < n := hn1
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have ceilLe : ⌈aN⌉₊ ≤ n := (le_max_right 1 ⌈aN⌉₊).trans hn
  have hN : aN ≤ (n : ℝ) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast ceilLe
  let L := 2 * Real.pi * (n : ℝ)
  let R := s * (n : ℝ)
  let H := R • A
  let Fm := (1 - b * s) • F
  let Fp := (1 + α) • F
  let δ := κ * s
  have hL : 0 < L := mul_pos pi₂ hnpos
  have hR : 1 ≤ R := (div_le_iff₀ hs).mp ((le_max_left _ _).trans hN) |>.trans_eq (mul_comm _ _)
  have hδScale : δ * L = 2 * Real.pi * κ * R := by dsimp only [δ, L, R]; ring
  have hδ : 1 ≤ δ * L / 64 := by
    have hc : (32 : ℝ) ≤ κ * Real.pi := (div_le_iff₀ Real.pi_pos).mp (le_max_left _ _)
    have hf := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2 * Real.pi * κ by positivity)
    rw [hδScale]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr (by nlinarith only [hc, hf])
  have Hbound (x : PhysicalSpace d) (hx : x ∈ H) : ‖x‖ ≤ Amax * R := by
    obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hx
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hR), mul_comm Amax]
    exact mul_le_mul_of_nonneg_left (Abound y hy) (zero_le_one.trans hR)
  have Hsmall (x : PhysicalSpace d) (hx : x ∈ H) (i : Fin d) : |x.ofLp i| ≤ L / 8 := by
    have ha := (lt_div_iff₀ (show 0 < 4 * Amax by positivity)).mp sA
    have hn := mul_le_mul_of_nonneg_right (show Amax * s ≤ Real.pi / 4 by linarith only [ha])
      hnpos.le
    have q : |x.ofLp i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact q.trans ((Hbound x hx).trans (by dsimp only [L, R]; linarith only [hn]))
  obtain ⟨inside, window⟩ := hRev n hn0 s hs ssRev
  have hkBound : Real.sqrt (d : ℝ) * δ ≤ b * s * ρ := by
    have h := mul_le_mul_of_nonneg_right bρ hs.le
    dsimp only [δ]
    nlinarith only [h]
  have haft : Real.sqrt (d : ℝ) * (Real.pi * L⁻¹) ≤ α * ρ := by
    have h := (div_le_iff₀ (show 0 < 2 * α * ρ by positivity)).mp ((le_max_right _ _).trans hN)
    calc
      _ = Real.sqrt (d : ℝ) / (2 * (n : ℝ)) := by
        dsimp only [L]; field_simp [Real.pi_ne_zero, hnpos.ne']
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [h])
  obtain ⟨padM, padP⟩ := eq10HomothetyPadding convF inradius hσ hσ1 hα
     (mul_nonneg hκ.le hs.le) (by positivity : 0 ≤ Real.pi * L⁻¹) hkBound haft
  obtain ⟨Km, hm⟩ := eq10_finite_lattice_modes Fm (hF.smul _) (inv_pos.mpr hL)
  obtain ⟨Kp, hp⟩ := eq10_finite_lattice_modes Fp (hF.smul _) (inv_pos.mpr hL)
  have Hcompact : IsCompact H := hA.smul R
  refine ⟨hL, inside, Km, Kp, hm, hp, ?_⟩
  intro z hz hz'
  exact eq10_fixed_body_aperture_action hd hL hR hδ (le_max_left _ _) Apos.le hδScale hRate
      Fm F Fp H hF.isClosed.measurableSet Hcompact.isClosed.measurableSet fF
        Hcompact.measure_lt_top.ne
      Fbound Hbound Hsmall inside window Km Kp hm hp padM padP hz hz'

end C181Broader
