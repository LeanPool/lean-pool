/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeTupleMomentNormalized
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCartesianPowerAngularSeries
import Mathlib.Tactic.NormNum

/-! # Eq14 Native Real Radius Profile Moments -/

public section
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped BigOperators ENNReal InnerProductSpace Pointwise

namespace C181Broader

/-- Actual finite profile is decreasing, bounded by double phase volume,
and vanishes at and above the original exponential depth ceiling. -/
theorem eq14_native_finite_profile_control {I : Type*} (ell : I → ℝ) (H : Finset I)
    (d : ℕ) (R C ν : ℝ) (hR : 0 < R)
    (h0 : ∀ i, 0 ≤ ell i) (hg : ∀ i, Real.exp (-C * R) ≤ 1 - ell i)
    (hCard : (H.card : ℝ) ≤ 2 * ν * R ^ d) :
    Antitone (eq14NativeFiniteProfile ell H d R) ∧
      (∀ t : ℝ, 0 ≤ eq14NativeFiniteProfile ell H d R t ∧
        eq14NativeFiniteProfile ell H d R t ≤ 2 * ν) ∧
      ∀ t : ℝ, C ≤ t → eq14NativeFiniteProfile ell H d R t = 0 := by
  let a (i : ↥H) : ℝ := -Real.log (1 - ell i.val) / R
  have hD (i : ↥H) : a i ≤ C := (eq14_native_mode_depth_bounds hR (h0 i.val) (hg i.val)).2
  have hRpow : 0 < R^d := pow_pos hR d
  refine ⟨?_, ?_, ?_⟩
  · intro t s hts
    change (eq14NativeStrictLevelCount a s : ℝ) / R^d ≤
      (eq14NativeStrictLevelCount a t : ℝ) / R^d
    apply div_le_div_of_nonneg_right _ hRpow.le
    apply Nat.cast_le.mpr
    change Finset.card (Finset.univ.filter (fun i => s < a i)) ≤
      Finset.card (Finset.univ.filter (fun i => t < a i))
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu, ht⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu, hts.trans_lt ht⟩
  · intro t
    change 0 ≤ (eq14NativeStrictLevelCount a t : ℝ) / R^d ∧
      (eq14NativeStrictLevelCount a t : ℝ) / R^d ≤ 2 * ν
    have hc : eq14NativeStrictLevelCount a t ≤ H.card :=
      (Finset.card_filter_le Finset.univ (fun i => t < a i)).trans_eq
        ((Finset.card_univ : Finset.card (Finset.univ : Finset ↥H) = Fintype.card ↥H).trans
          (Fintype.card_coe H))
    exact ⟨div_nonneg (Nat.cast_nonneg _) hRpow.le,
      (div_le_iff₀ hRpow).2 ((Nat.cast_le.mpr hc).trans hCard)⟩
  · intro t ht
    have hE : Finset.univ.filter (fun i => t < a i) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun i hi =>
        (not_lt_of_ge ((hD i).trans ht)) (Finset.mem_filter.mp hi).2)
    change ((Finset.univ.filter (fun i => t < a i)).card : ℝ) / R^d = 0
    rw [hE, Finset.card_empty, Nat.cast_zero, zero_div]

/-- For each true real R≥1, the exact angular physical tuple series and
the moments of one original finite profile agree up to Eq. (47)'s
quantified O(1/R) error, simultaneously for every finite positive power.
This theorem does not take the profile limit or assume a stochastic law. -/
theorem eq14_actual_real_radius_profile_moment_bound {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (ha : IsCompact A) (hf : IsCompact F)
    (ca : Convex ℝ A) (cf : Convex ℝ F)
    (ia : (interior A).Nonempty) (ifreq : (interior F).Nonempty)
    {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L) :
    let _ : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq14_compact_cycle_band_finite
      F hf
    let _ : IsFiniteMeasure (volume.restrict (R • A)) :=
      isFiniteMeasure_restrict.mpr (ha.smul R).measure_lt_top.ne
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict (R • A))
    let ν := volume.real A * volume.real F / (2 * Real.pi)^d
    let C := eq10EscapeRate M L
    ∃ (I : Type) (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (R • A)))) (ell : I → ℝ) (H :
      Finset I),
      (∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) ∧
      (∀ i, i ∈ H ↔ (1 : ℝ) / 2 ≤ ell i) ∧ (H.card : ℝ) ≤ 2 * ν * R^d ∧
      Antitone (eq14NativeFiniteProfile ell H d R) ∧
      (∀ t : ℝ, 0 ≤ eq14NativeFiniteProfile ell H d R t ∧
        eq14NativeFiniteProfile ell H d R t ≤ 2 * ν) ∧
      (∀ t : ℝ, C ≤ t → eq14NativeFiniteProfile ell H d R t = 0) ∧
      ∀ n : ℕ,
        let W := eq14NativePowerBody A n
        let P := eq14NativePowerBody F n
        let Z := eq10AngularSeries P (R • W) 0
        0 < Z ∧
        |(-Real.log Z) / R^((n + 1) * d + 1) -
          ∫ t in Ioc (0 : ℝ) C, (eq14NativeFiniteProfile ell H d R t)^(n + 1)| ≤
          ((2 * ν)^(n + 1) * Real.log (n + 1) + 2 * ν^(n + 1)) / R := by
  intro _ _ G ν C
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨I, u, ell, he, hg, hs, hTrace, hPowers⟩ :=
    eq14_native_power_actual_angular_hard_factor hd A F ha hf ca cf ia ifreq hM hL hR hP hA
  have hn (i : I) : 0 ≤ ell i := (hg i).1
  have hb (i : I) : Real.exp (-C * R) ≤ 1 - ell i := (hg i).2
  obtain ⟨H, hH, hCard⟩ := eq14_half_threshold_native_finite ell hn hs
  have hCard' : (H.card : ℝ) ≤ 2 * ν * R^d :=
    (hCard.trans (mul_le_mul_of_nonneg_left hTrace (by norm_num))).trans_eq (mul_assoc _ _ _).symm
  obtain ⟨hAnti, hBounds, hSupport⟩ := eq14_native_finite_profile_control ell H d R C ν hR0 hn hb
    hCard'
  refine ⟨I, u, ell, H, he, hH, hCard', hAnti, hBounds, hSupport, fun n => ?_⟩
  intro W P Z
  obtain ⟨hz, hHard⟩ := hPowers n
  refine ⟨hz, ?_⟩
  have hZ : -Real.log Z = ∑' p : Fin (n + 1) → I, -Real.log (1 - ∏ j, ell (p j)) := hHard
  rw [hZ]
  exact eq14_native_profile_moment_error ell H d n R C ν hR0 hn hb hs hH hCard hTrace

end C181Broader
