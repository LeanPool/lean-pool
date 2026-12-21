/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellSmoothFrontier
public import LeanPool.TwoHarmonicPrice.NativeTiltedCellCoefficients

/-! # Positive relative noise changes the literal native IVP continuously -/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped Topology ContDiff

namespace C201.AppendixB.SmoothCell
open C201.TiltedCell C201.SpikeTransfer

/-- Maps the response scaled by the squared mode number into the momentum coordinate. -/
def noiseOperator (n : ℕ) : Op :=
  (0 : State →L[ℝ] ℂ).prod ((((n : ℝ) ^ 2 : ℝ) • fCoord).prod 0)

@[simp]
theorem noiseOperator_apply (n : ℕ) (v : State) :
    noiseOperator n v = (0, ((n : ℝ) ^ 2 : ℝ) • v.1, 0) :=
  rfl

theorem cell_noise_coefficient (n : ℕ) (m b ε r : ℝ) :
    coefficient (cellA m b ε n) r = coefficient (cellA m b 0 n) r + ε • noiseOperator n := by
  apply ContinuousLinearMap.ext
  intro v
  ext <;> simp [coefficient, Complex.real_smul, cellA_apply]
  ring

/-- For the same density and phase, the arbitrary-ε scalar system equals the
literal three-coordinate IVP. -/
theorem physical_matches_native_noise (n : ℕ) {L m b ε : ℝ} {ρ : ℝ → ℝ} {f p : ℝ → ℂ}
    (hρ : ContinuousOn ρ (Icc 0 L))
    (h :
      CellEnergy.Solves m b (fun t ↦ ρ t + ε * (n : ℝ) ^ 2) (fun t ↦ ρ t • Cell.phase n t) L f
        p)
    {U : ℝ → State} (hU0 : U 0 = liftPair (f 0, p 0) + phaseSeed)
    (hU : ∀ t ∈ Icc 0 L, HasDerivAt U (coefficient (cellA m b ε n) (ρ t) (U t)) t) :
    EqOn U (fun t ↦ (f t, p t, Cell.phase n t)) (Icc 0 L) := by
  let A := fun t ↦ coefficient (cellA m b ε n) (ρ t)
  let x : State := (f 0, p 0, 1)
  have hA (w : State) : ContinuousOn (fun t ↦ A t w) (Icc 0 L) := by
    change ContinuousOn (fun t ↦ cellA m b ε n w + ρ t • cellJ w) _
    exact continuousOn_const.add (hρ.smul continuousOn_const)
  apply GlobalIVP.global_linear_ivp_unique A (fun _ ↦ 0) hA (z := x)
  · exact
      ⟨by simpa [x, phaseSeed] using hU0, fun t ht ↦ by
        simpa [A] using (hU t ht).hasDerivWithinAt⟩
  · refine ⟨by simp [x], fun t ht ↦ ?_⟩
    have hd := (h.1 t ht).prodMk ((h.2 t ht).prodMk (phase_hasDerivAt n t).hasDerivWithinAt)
    convert hd using 1
    rw [add_zero]
    change
      cellA m b ε (n : ℤ) (f t, p t, Cell.phase n t) +
          ρ t • cellJ (f t, p t, Cell.phase n t) =
        _
    rw [cellODE_readback]
    simp only [Complex.real_smul, Prod.mk.injEq, Int.cast_natCast, and_true]
    constructor
    · simp
    · push_cast
      ring

/-- Uniform perturbation of two actual IVP curves. Only the explicit noise
term differs; no regularity of the response as a function of noise is assumed. -/
theorem native_noise_curve_bound {L K C ε : ℝ} {B : ℝ → Op} {D : Op} {U V : ℝ → State}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hB : ∀ t ∈ Icc 0 L, ‖B t + ε • D‖ ≤ K)
    (hU : ∀ t ∈ Icc 0 L, HasDerivAt U (B t (U t)) t)
    (hV : ∀ t ∈ Icc 0 L, HasDerivAt V ((B t + ε • D) (V t)) t)
    (hUbound : ∀ t ∈ Icc 0 L, ‖U t‖ ≤ C) :
    ∀ t ∈ Icc 0 L, ‖V t - U t‖ ≤ gronwallBound ‖V 0 - U 0‖ K (|ε| * ‖D‖ * C) L := by
  let W := fun t ↦ V t - U t
  let W' := fun t ↦ (B t + ε • D) (W t) + ε • D (U t)
  have hVc : ContinuousOn V (Icc 0 L) := fun t ht ↦ (hV t ht).continuousAt.continuousWithinAt
  have hUc : ContinuousOn U (Icc 0 L) := fun t ht ↦ (hU t ht).continuousAt.continuousWithinAt
  have hWc : ContinuousOn W (Icc 0 L) := hVc.sub hUc
  have hWder (t : ℝ) (ht : t ∈ Ico 0 L) : HasDerivWithinAt W (W' t) (Ici t) t := by
    have hs := Ico_subset_Icc_self ht
    convert ((hV t hs).fun_sub (hU t hs)).hasDerivWithinAt using 1
    simp only [W', W, add_apply, smul_apply, map_sub]
    abel
  have hD (t : ℝ) (ht : t ∈ Icc 0 L) : ‖W' t‖ ≤ K * ‖W t‖ + |ε| * ‖D‖ * C := by
    calc
      ‖W' t‖ ≤ ‖(B t + ε • D) (W t)‖ + ‖ε • D (U t)‖ := norm_add_le _ _
      _ ≤ K * ‖W t‖ + |ε| * ‖D‖ * C := by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        have h₁ :=
          ((B t + ε • D).le_opNorm (W t)).trans
            (mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _))
        have h₂ :=
          (D.le_opNorm (U t)).trans (mul_le_mul_of_nonneg_left (hUbound t ht) (norm_nonneg _))
        exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
  intro t ht
  have hg :=
    norm_le_gronwallBound_of_norm_deriv_right_le hWc hWder (δ := ‖W 0‖) le_rfl (K := K) (ε :=
      |ε| * ‖D‖ * C) (fun x hx ↦ hD x (Ico_subset_Icc_self hx)) t ht
  simpa only [sub_zero] using
    hg.trans
      (gronwallBound_mono (norm_nonneg (W 0)) (by positivity) hK
        (show t - 0 ≤ L by linarith [ht.2]))

/-- The only reference transfer bound is a native homogeneous IVP bound. -/
theorem native_reference_curve_bound {L K : ℝ} {B : ℝ → Op} {U : ℝ → State} (hK : 0 ≤ K)
    (hB : ∀ t ∈ Icc 0 L, ‖B t‖ ≤ K) (hU : ∀ t ∈ Icc 0 L, HasDerivAt U (B t (U t)) t) :
    ∀ t ∈ Icc 0 L, ‖U t‖ ≤ ‖U 0‖ * Real.exp (K * L) := by
  have hUc : ContinuousOn U (Icc 0 L) := fun t ht ↦ (hU t ht).continuousAt.continuousWithinAt
  have hUd (t : ℝ) (ht : t ∈ Ico 0 L) : HasDerivWithinAt U (B t (U t)) (Ici t) t :=
    (hU t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hB' (t : ℝ) (ht : t ∈ Ico 0 L) : ‖B t (U t)‖ ≤ K * ‖U t‖ + 0 := by
    rw [add_zero]
    exact
      ((B t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hB t (Ico_subset_Icc_self ht)) (norm_nonneg _))
  intro t ht
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hUc hUd le_rfl hB' t ht
  rw [gronwallBound_ε0, sub_zero] at hg
  exact
    hg.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK))
        (norm_nonneg _))

/-- The finite-dimensional positive-density mismatch is invertible even at
zero relative noise. The auxiliary phase component is zero in its kernel. -/
theorem noisy_mismatch_isUnit (n : ℕ) {m b L ε : ℝ} {ρ : ℝ → ℝ} {Q : Op} (hm : 0 < m)
    (hL : 0 < L) (hε : 0 ≤ ε) (hρ : ∀ t ∈ Icc 0 L, 0 < ρ t)
    (hQ :
      ∀ x : State,
        ∃ U : ℝ → State,
          U 0 = x ∧
            (∀ t ∈ Icc 0 L, HasDerivAt U (coefficient (cellA m b ε n) (ρ t) (U t)) t) ∧
              Q x = U L) :
    IsUnit (mismatch (Cell.phase n L) Q) := by
  let M := mismatch (Cell.phase n L) Q
  have hker (x : Pair) (hx : M x = 0) : x = 0 := by
    obtain ⟨U, h0, hU, he⟩ := hQ (liftPair x)
    let g : ℝ → ℂ := fun t ↦ (U t).2.2
    let f : ℝ → ℂ := fun t ↦ (U t).1
    let p : ℝ → ℂ := fun t ↦ (U t).2.1
    let μ := Complex.I * (n : ℂ)
    have hg (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivAt g (μ * g t) t := by
      have hh := gCoord.hasFDerivAt.comp_hasDerivAt t (hU t ht)
      change HasDerivAt g ((cellA m b ε (n : ℤ) (U t) + ρ t • cellJ (U t)).2.2) t at hh
      rw [cellODE_readback] at hh
      simpa only [μ, g, Int.cast_natCast] using hh
    have hgc : ContinuousOn g (Icc 0 L) := fun t ht ↦
      (hg t ht).continuousAt.continuousWithinAt
    have hg0 : g 0 = 0 := by simp [g, h0]
    have hgz :=
      eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hgc
        (fun t ht ↦ (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hg0
        (fun t _ ↦ (norm_mul μ (g t)).le)
    have hs : CellEnergy.Solves m b (fun t ↦ ρ t + ε * (n : ℝ) ^ 2) (fun _ ↦ 0) L f p := by
      constructor
      · intro t ht
        have hh := fCoord.hasFDerivAt.comp_hasDerivAt t (hU t ht)
        change HasDerivAt f ((cellA m b ε (n : ℤ) (U t) + ρ t • cellJ (U t)).1) t at hh
        rw [cellODE_readback] at hh
        convert hh.hasDerivWithinAt using 1
        simp [p, Complex.real_smul]
      · intro t ht
        have hh := pCoord.hasFDerivAt.comp_hasDerivAt t (hU t ht)
        change HasDerivAt p ((cellA m b ε (n : ℤ) (U t) + ρ t • cellJ (U t)).2.1) t at hh
        rw [cellODE_readback] at hh
        convert hh.hasDerivWithinAt using 1
        simp only [p, f, Complex.real_smul, Int.cast_natCast, sub_zero]
        change
          _ =
            -((b / m : ℝ) : ℂ) * (U t).2.1 + ((ε * (n : ℝ) ^ 2 : ℝ) : ℂ) * (U t).1 +
              (ρ t : ℂ) * ((U t).1 - g t)
        rw [hgz t ht]
        push_cast
        ring
    have htw : pair (U L) = Cell.phase n L • pair (U 0) := by
      rw [← he, h0, show pair (liftPair x) = x by simp]
      exact sub_eq_zero.mp hx
    have hh :=
      CellEnergy.physical_homogeneous_eq_zero (n : ℤ) ρ hm hL hε hρ (by simpa using hs)
        (by rw [cell_phase_agrees]; exact congrArg Prod.fst htw)
        (by rw [cell_phase_agrees]; exact congrArg Prod.snd htw) 0 ⟨le_rfl, hL.le⟩
    exact Prod.ext (by simpa [f, h0] using hh.1) (by simpa [p, h0] using hh.2)
  have hi : Injective M := by
    intro x y h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
  exact
    ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hi, (LinearMap.injective_iff_surjective (f := M.toLinearMap)).mp hi⟩

end C201.AppendixB.SmoothCell
