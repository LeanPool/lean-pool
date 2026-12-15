/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence

/-! Passing a uniform bound between finite windows to the infimum over all integer heights. -/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace FPPCurvature

private theorem match_window_iInf_mono {f : ℤ → ℝ} (hf : BddBelow (range f))
    {W R R' : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R) (hRR' : R ≤ R') :
    (⨅ i : {i : ℤ // |(i : ℝ)| ≤ R' * W}, f i) ≤ ⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * W}, f i := by
  let : Nonempty {i : ℤ // |(i : ℝ)| ≤ R * W} :=
    ⟨⟨0, by simpa only [Int.cast_zero, abs_zero] using mul_nonneg hR hW⟩⟩
  have hb : BddBelow (range fun i : {i : ℤ // |(i : ℝ)| ≤ R' * W} => f i) :=
    hf.mono (by rintro _ ⟨i, rfl⟩; exact mem_range_self i.val)
  exact le_ciInf fun i => ciInf_le hb ⟨i.val, i.property.trans (mul_le_mul_of_nonneg_right hRR' hW)⟩

private theorem match_window_tendsto {f : ℤ → ℝ} (hf : BddBelow (range f))
    {W R : ℝ} (hW : 0 < W) (hR : 0 ≤ R) :
    Tendsto (fun j : ℕ => ⨅ i : {i : ℤ // |(i : ℝ)| ≤ (R + j) * W}, f i)
      atTop (𝓝 (⨅ i : ℤ, f i)) := by
  let V (j : ℕ) := ⨅ i : {i : ℤ // |(i : ℝ)| ≤ (R + j) * W}, f i
  have hVR (j : ℕ) : 0 ≤ R + (j : ℝ) := add_nonneg hR (Nat.cast_nonneg _)
  have hlo (j : ℕ) : (⨅ i : ℤ, f i) ≤ V j := by
    let : Nonempty {i : ℤ // |(i : ℝ)| ≤ (R + j) * W} :=
      ⟨⟨0, by simpa only [Int.cast_zero, abs_zero] using mul_nonneg (hVR j) hW.le⟩⟩
    exact le_ciInf fun i => ciInf_le hf i.val
  have hB : BddBelow (range V) := ⟨_, by rintro _ ⟨j, rfl⟩; exact hlo j⟩
  have hanti : Antitone V := fun i j hij =>
    match_window_iInf_mono hf hW.le (hVR i) (add_le_add_right (by exact_mod_cast hij) R)
  have hInf : (⨅ j : ℕ, V j) = ⨅ i : ℤ, f i := by
    refine le_antisymm (le_ciInf fun i => ?_) (le_ciInf hlo)
    let j := ⌈|(i : ℝ)| / W⌉₊
    have hj : |(i : ℝ)| ≤ (R + (j : ℝ)) * W :=
      (div_le_iff₀ hW).mp ((Nat.le_ceil _).trans (le_add_of_nonneg_left hR))
    apply (ciInf_le hB j).trans
    have hh : BddBelow (range fun i : {i : ℤ // |(i : ℝ)| ≤ (R + j) * W} => f i) :=
      hf.mono (by rintro _ ⟨i, rfl⟩; exact mem_range_self i.val)
    exact ciInf_le hh ⟨i, hj⟩
  rw [← hInf]
  exact tendsto_atTop_ciInf hanti hB

theorem match_integral_window_difference {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℤ → ℝ) (hf : ∀ i, Measurable fun ω => f ω i)
    (hB : ∀ᵐ ω ∂P, BddBelow (range (f ω))) {W R A : ℝ} (hW : 0 < W) (hR : 0 ≤ R)
    (hfull : Integrable (fun ω => ⨅ i : ℤ, f ω i) P)
    (hwindow : Integrable (fun ω => ⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * W}, f ω i) P)
    (hD : ∀ R' : ℝ, R ≤ R' → ∫ ω,
      |(⨅ i : {i : ℤ // |(i : ℝ)| ≤ R' * W}, f ω i) -
        (⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * W}, f ω i)| ∂P ≤ A) :
    |(∫ ω, ⨅ i : ℤ, f ω i ∂P) - ∫ ω, ⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * W}, f ω i ∂P| ≤ A := by
  let V (R' : ℝ) (ω : Ω) := ⨅ i : {i : ℤ // |(i : ℝ)| ≤ R' * W}, f ω i
  let U (ω : Ω) := ⨅ i : ℤ, f ω i
  let g (j : ℕ) (ω : Ω) := |V (R + j) ω - V R ω|
  let g₀ (ω : Ω) := |U ω - V R ω|
  have hV (R' : ℝ) : Measurable (V R') := Measurable.iInf fun i => hf i.val
  have hgm (j : ℕ) : AEStronglyMeasurable (g j) P :=
    (continuous_abs.measurable.comp ((hV (R + j)).sub (hV R))).aestronglyMeasurable
  have hgi : Integrable g₀ P := by
    simpa only [g₀, U, V, Pi.sub_apply, Real.norm_eq_abs] using (hfull.sub hwindow).norm
  have hdom (j : ℕ) : ∀ᵐ ω ∂P, ‖g j ω‖ ≤ g₀ ω := by
    filter_upwards [hB] with ω hb
    let : Nonempty {i : ℤ // |(i : ℝ)| ≤ (R + j) * W} :=
      ⟨⟨0, by
        simpa only [Int.cast_zero, abs_zero] using
          mul_nonneg (add_nonneg hR (Nat.cast_nonneg j)) hW.le⟩⟩
    have h₁ : U ω ≤ V (R + j) ω := le_ciInf fun i => ciInf_le hb i.val
    have h₂ : V (R + j) ω ≤ V R ω :=
      match_window_iInf_mono hb hW.le hR (le_add_of_nonneg_right (Nat.cast_nonneg j))
    change ‖|V (R + j) ω - V R ω|‖ ≤ |U ω - V R ω|
    rw [Real.norm_eq_abs, abs_abs, abs_of_nonpos (sub_nonpos.mpr h₂),
      abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
    exact neg_le_neg (sub_le_sub_right h₁ _)
  have hlim : ∀ᵐ ω ∂P, Tendsto (g · ω) atTop (𝓝 (g₀ ω)) := by
    filter_upwards [hB] with ω hω
    exact ((match_window_tendsto hω hW hR).sub_const (V R ω)).abs
  have hI := tendsto_integral_of_dominated_convergence g₀ hgm hgi hdom hlim
  have hbound : ∫ ω, g₀ ω ∂P ≤ A := le_of_tendsto hI
    (Eventually.of_forall fun j => hD (R + j) (le_add_of_nonneg_right (Nat.cast_nonneg j)))
  change |(∫ ω, U ω ∂P) - ∫ ω, V R ω ∂P| ≤ A
  rw [← integral_sub hfull hwindow]
  exact abs_integral_le_integral_abs.trans hbound

end FPPCurvature
