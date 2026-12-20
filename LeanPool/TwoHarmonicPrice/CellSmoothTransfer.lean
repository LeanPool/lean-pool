/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.RingTheory.Finiteness.Prod

public import LeanPool.TwoHarmonicPrice.C201.TiltedCellSpike
public import LeanPool.TwoHarmonicPrice.GlobalLinearIVP
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Ring.Units

/-! # Transfer from the left edge of a concentrated C201 speed-cell density -/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped Topology

namespace C201.AppendixB.SmoothCell
open C201.TiltedCell C201.SpikeTransfer

/-- The continuous real-linear endomorphisms of the full cell state. -/
abbrev Op :=
  State →L[ℝ] State

/-- Adds the shear generator scaled by the local density to the free generator. -/
def coefficient (A : Op) (r : ℝ) : Op :=
  A + r • cellJ

/-- Evolves the initial state by the exponential of the free generator. -/
def freeOrbit (A : Op) (v : State) (t : ℝ) : State :=
  (NormedSpace.exp (t • A)) v

@[simp]
theorem freeOrbit_zero (A : Op) (v : State) : freeOrbit A v 0 = v := by
  unfold freeOrbit
  have h : (0 : ℝ) • A = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change (0 : ℝ) • A x = 0
    exact zero_smul ℝ _
  rw [h, NormedSpace.exp_zero]
  rfl

theorem freeOrbit_hasDerivAt (A : Op) (v : State) (t : ℝ) :
    HasDerivAt (freeOrbit A v) (A (freeOrbit A v t)) t := by
  have h :=
    (ContinuousLinearMap.apply ℝ State v).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' A t)
  exact h

theorem background_flow {A : Op} {U : ℝ → State} {a z r : ℝ}
    (hU : ∀ t ∈ Icc a z, HasDerivAt U (coefficient A r (U t)) t) :
    ∀ t ∈ Icc a z, U t = freeOrbit (coefficient A r) (U a) (t - a) := by
  let B := coefficient A r
  let F := fun t : ℝ ↦ freeOrbit B (U a) (t - a)
  have hF (t : ℝ) : HasDerivAt F (B (F t)) t := by
    have hs : HasDerivAt (fun x : ℝ ↦ x - a) 1 t := (hasDerivAt_id t).sub_const a
    have hd := (freeOrbit_hasDerivAt B (U a) (t - a)).scomp t hs
    simpa only [F, Function.comp_def, one_smul] using hd
  have hcU : ContinuousOn U (Icc a z) := fun t ht ↦ (hU t ht).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun t ↦ U t - F t) (Icc a z) :=
    hcU.sub (fun t _ ↦ (hF t).continuousAt.continuousWithinAt)
  have hd (t : ℝ) (ht : t ∈ Ico a z) :
    HasDerivWithinAt (fun s ↦ U s - F s) (B (U t - F t)) (Ici t) t := by
    rw [map_sub]
    exact ((hU t (Ico_subset_Icc_self ht)).fun_sub (hF t)).hasDerivWithinAt
  have hzero :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hc hd
      (show U a - F a = 0 by simp [F]) (fun t _ ↦ B.le_opNorm (U t - F t))
  exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)

/-- Two endpoint evaluations in the actual homogeneous ODE. -/
theorem exists_native_evaluations {L a : ℝ} (hL : 0 ≤ L) (ha : a ∈ Icc 0 L) (A : Op)
    (ρ : ℝ → ℝ) (hc : ContinuousOn ρ (Icc 0 L)) :
    ∃ P Q : Op,
      ∀ x : State,
        ∃ U : ℝ → State,
          U 0 = x ∧
            (∀ t ∈ Icc 0 L, HasDerivAt U (coefficient A (ρ t) (U t)) t) ∧
              P x = U a ∧ Q x = U L := by
  let B := fun t ↦ coefficient A (ρ t)
  let b := fun _ : ℝ ↦ (0 : State)
  have hB (x : State) : ContinuousOn (fun t ↦ B t x) (Icc 0 L) := by
    change ContinuousOn (fun t ↦ A x + ρ t • cellJ x) _
    exact continuousOn_const.add (hc.smul continuousOn_const)
  have hex (x : State) :
    ∃ U : ℝ → State,
      GlobalIVP.Solves B b L x U ∧
        ∀ t ∈ Icc 0 L, HasDerivAt U (coefficient A (ρ t) (U t)) t := by
    obtain ⟨U, hU, hd⟩ := GlobalIVP.exists_global_linear_ivp B b hL hB continuousOn_const x
    exact ⟨U, hU, fun t ht ↦ by simpa [B, b] using hd t ht⟩
  choose U hU hd using hex
  have hadd (x y : State) : GlobalIVP.Solves B b L (x + y) (fun t ↦ U x t + U y t) := by
    refine ⟨by simp [(hU x).1, (hU y).1], fun t ht ↦ ?_⟩
    simpa only [b, add_zero, map_add] using ((hU x).2 t ht).fun_add ((hU y).2 t ht)
  have hsmul (r : ℝ) (x : State) : GlobalIVP.Solves B b L (r • x) (fun t ↦ r • U x t) := by
    refine ⟨by simp [(hU x).1], fun t ht ↦ ?_⟩
    simpa only [b, add_zero, map_smul] using ((hU x).2 t ht).fun_const_smul r
  let Eval (t : ℝ) (ht : t ∈ Icc 0 L) : State →ₗ[ℝ] State :=
    { toFun := fun x ↦ U x t
      map_add' := fun x y ↦
        GlobalIVP.global_linear_ivp_unique B b hB (hU (x + y)) (hadd x y) ht
      map_smul' := fun r x ↦
        GlobalIVP.global_linear_ivp_unique B b hB (hU (r • x)) (hsmul r x) ht }
  exact
    ⟨(Eval a ha).toContinuousLinearMap, (Eval L ⟨hL, le_rfl⟩).toContinuousLinearMap, fun x ↦
      ⟨U x, (hU x).1, hd x, rfl, rfl⟩⟩

/-- The actual left-to-right pulse evaluations converge in operator norm, and
the actual complete-period evaluations converge to free motion after the jump. -/
theorem native_evaluations_tendsto {L : ℝ} (hL : 0 ≤ L) {A : Op} {δ r : ℕ → ℝ}
    {ρ q : ℕ → ℝ → ℝ} {P Q : ℕ → Op} (hδ : ∀ k, δ k ∈ Icc 0 L) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hr0 : Tendsto r atTop (𝓝 0)) (hρright : ∀ k t, t ∈ Icc (δ k) L → ρ k t = r k)
    (hq0 : ∀ k, q k 0 = 0) (hqder : ∀ k t, t ∈ Icc 0 (δ k) → HasDerivAt (q k) (ρ k t) t)
    (hqbound : ∀ k t, t ∈ Icc 0 (δ k) → |q k t| ≤ L)
    (hqend : Tendsto (fun k ↦ q k (δ k)) atTop (𝓝 L))
    (hPQ :
      ∀ (k : ℕ) (x : State),
        ∃ U : ℝ → State,
          U 0 = x ∧
            (∀ t ∈ Icc 0 L, HasDerivAt U (coefficient A (ρ k t) (U t)) t) ∧
              P k x = U (δ k) ∧ Q k x = U L) :
    Tendsto P atTop (𝓝 (shear cellJ L)) ∧
      Tendsto Q atTop (𝓝 ((NormedSpace.exp (L • A)).comp (shear cellJ L))) := by
  let S := 1 + L * ‖cellJ‖
  let C := S ^ 2 * ‖A‖
  let B := fun d : ℝ ↦ S * C * Real.exp (C * d) * d
  have hB : Tendsto (fun k ↦ B (δ k)) atTop (𝓝 0) := by
    have hc : ContinuousAt B 0 := by dsimp [B]; fun_prop
    simpa only [B, mul_zero, Function.comp_def] using hc.tendsto.comp hδ0
  have hE : Tendsto (fun k ↦ P k - shear cellJ (q k (δ k))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hB
    refine
      ContinuousLinearMap.opNorm_le_bound _ (by have := (hδ k).1; dsimp [B, C, S]; positivity)
        (fun v ↦ ?_)
    obtain ⟨U, h0, hU, hP, _⟩ := hPQ k v
    have hpulse :=
      (pulse_bounds A cellJ cellJ_nilpotent (hδ k).1 hL (hq0 k) (hqder k)
          (fun t ht ↦ hU t ⟨ht.1, ht.2.trans (hδ k).2⟩) (hqbound k) (δ k)
          ⟨(hδ k).1, le_rfl⟩).2
    change ‖P k v - shear cellJ (q k (δ k)) v‖ ≤ B (δ k) * ‖v‖
    rw [hP]
    convert hpulse using 1
    · rw [h0]
    · rw [h0, sub_zero]
      dsimp [B, C, S]
      ring
  have hS : Tendsto (fun k ↦ shear cellJ (q k (δ k))) atTop (𝓝 (shear cellJ L)) := by
    have hc : Continuous (fun d : ℝ ↦ shear cellJ d) := by
      unfold shear
      fun_prop
    exact (hc.tendsto _).comp hqend
  have hP : Tendsto P atTop (𝓝 (shear cellJ L)) := by
    simpa only [zero_add, sub_add_cancel] using hE.add hS
  have hQform (k : ℕ) :
    Q k = (NormedSpace.exp ((L - δ k) • coefficient A (r k))).comp (P k) := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨U, _, hU, hP, hQ⟩ := hPQ k x
    have hB (t : ℝ) (ht : t ∈ Icc (δ k) L) : HasDerivAt U (coefficient A (r k) (U t)) t := by
      rw [← hρright k t ht]
      exact hU t ⟨(hδ k).1.trans ht.1, ht.2⟩
    rw [ContinuousLinearMap.comp_apply, hP]
    exact hQ.trans (background_flow hB L ⟨(hδ k).2, le_rfl⟩)
  have hflow :
    Tendsto (fun k ↦ NormedSpace.exp ((L - δ k) • coefficient A (r k))) atTop
      (𝓝 (NormedSpace.exp (L • A))) := by
    have hcont : Continuous (NormedSpace.exp : Op → Op) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
    apply (hcont.tendsto _).comp
    have hr : Tendsto (fun k ↦ coefficient A (r k)) atTop (𝓝 A) := by
      have h := (tendsto_const_nhds (x := A)).add (hr0.smul (tendsto_const_nhds (x := cellJ)))
      have hzero : A + (0 : ℝ) • cellJ = A := by
        apply ContinuousLinearMap.ext
        intro x
        change A x + (0 : ℝ) • cellJ x = A x
        rw [zero_smul ℝ, add_zero]
      rw [hzero] at h
      exact h
    simpa only [sub_zero] using ((tendsto_const_nhds (x := L)).sub hδ0).smul hr
  refine ⟨hP, ?_⟩
  have h := hflow.mul hP
  simp only [ContinuousLinearMap.mul_def] at h
  exact h.congr (fun k ↦ (hQform k).symm)

end C201.AppendixB.SmoothCell
