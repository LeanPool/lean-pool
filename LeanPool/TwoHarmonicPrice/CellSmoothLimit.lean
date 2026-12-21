/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellSmoothObservable

/-! # The smooth tilted cell recovers the atomic mode response -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace C201.AppendixB.SmoothCell
open C201.TiltedCell C201.SpikeTransfer

/-- At fixed positive mass and period, every positive continuous exact-mass
cell with shrinking support above a vanishing constant background has native
twisted BVP solutions whose density-weighted scalar tends to the atomic value.

The period begins at the left edge of the pulse. No limiting response or
boundary matrix is taken as an input. -/
theorem positive_shrinking_cell_response (n : ℕ) {m L u : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hu : 0 ≤ u) {δ r : ℕ → ℝ} {ρ : ℕ → ℝ → ℝ} (hδ : ∀ k, δ k ∈ Icc 0 L)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (hr0 : Tendsto r atTop (𝓝 0)) (hρ : ∀ k, Continuous (ρ k))
    (hρpos : ∀ k t, t ∈ Icc 0 L → 0 < ρ k t) (hρright : ∀ k t, t ∈ Icc (δ k) L → ρ k t = r k)
    (hmass : ∀ k, (∫ t in 0..L, ρ k t) = L) :
    ∃ f p : ℕ → ℝ → ℂ,
      (∀ k,
          CellEnergy.Solves m (Cell.drift m L u) (fun t ↦ ρ k t + 0 * (n : ℝ) ^ 2)
              (fun t ↦ ρ k t • Cell.phase n t) L (f k) (p k) ∧
            f k L = Cell.phase n L * f k 0 ∧ p k L = Cell.phase n L * p k 0) ∧
        Tendsto (fun k ↦ observable n L (ρ k) (f k)) atTop
          (𝓝 (Cell.atomicResponse n m L u)) := by
  let A := cellA m (Cell.drift m L u) 0 n
  let q := fun k t ↦ ∫ s in 0..t, ρ k s
  have hex (k : ℕ) := exists_native_evaluations hL.le (hδ k) A (ρ k) (hρ k).continuousOn
  choose P Q hPQ using hex
  have hq0 (k : ℕ) : q k 0 = 0 := intervalIntegral.integral_same
  have hqder (k : ℕ) (t : ℝ) : HasDerivAt (q k) (ρ k t) t := by
    apply
      intervalIntegral.integral_hasDerivAt_right ((hρ k).intervalIntegrable _ _)
        (hρ k).aestronglyMeasurable.stronglyMeasurableAtFilter (hρ k).continuousAt
  have htail (k : ℕ) (t : ℝ) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hρ k).intervalIntegrable (μ := volume) 0 t)
      ((hρ k).intervalIntegrable (μ := volume) t L)
  have hqbound (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 L) : |q k t| ≤ L := by
    have hn :=
      intervalIntegral.integral_nonneg (μ := volume) ht.1
        (fun s hs ↦ (hρpos k s ⟨hs.1, hs.2.trans ht.2⟩).le)
    have hn' :=
      intervalIntegral.integral_nonneg (μ := volume) ht.2
        (fun s hs ↦ (hρpos k s ⟨ht.1.trans hs.1, hs.2⟩).le)
    rw [abs_of_nonneg hn]
    change (∫ s in 0..t, ρ k s) ≤ L
    linarith [htail k t, hmass k]
  have hqform (k : ℕ) : q k (δ k) = L - r k * (L - δ k) := by
    have hright : (∫ t in (δ k)..L, ρ k t) = r k * (L - δ k) := by
      rw [intervalIntegral.integral_congr
          (fun t ht ↦ hρright k t (by simpa only [uIcc_of_le (hδ k).2] using ht))]
      simp [mul_comm]
    dsimp [q]
    linarith [htail k (δ k), hmass k, hright]
  have hqend : Tendsto (fun k ↦ q k (δ k)) atTop (𝓝 L) := by
    simpa only [hqform, sub_zero, zero_mul] using
      (tendsto_const_nhds (x := L)).sub (hr0.mul ((tendsto_const_nhds (x := L)).sub hδ0))
  have hQ :=
    (native_evaluations_tendsto hL.le hδ hδ0 hr0 hρright hq0 (fun k t _ ↦ hqder k t)
        (fun k t ht ↦ hqbound k t ⟨ht.1, ht.2.trans (hδ k).2⟩) hqend hPQ).2
  have hbvp (k : ℕ) :
    ∃ fk pk : ℝ → ℂ,
      CellEnergy.Solves m (Cell.drift m L u) (fun t ↦ ρ k t + 0 * (n : ℝ) ^ 2)
          (fun t ↦ ρ k t • Cell.phase n t) L fk pk ∧
        fk L = Cell.phase n L * fk 0 ∧ pk L = Cell.phase n L * pk 0 := by
    obtain ⟨f, p, hder, hf, hp, _⟩ :=
      TwistedCell.exists_unique_physical_twisted_cell (n : ℤ) (ρ k) (b := Cell.drift m L u) hm
        hL (eps := 0) le_rfl (hρ k).continuousOn (hρpos k)
    exact
      ⟨f, p, by simpa [cell_phase_agrees] using hder, by
        simpa only [cell_phase_agrees] using hf, by simpa only [cell_phase_agrees] using hp⟩
  choose f p hfp using hbvp
  let x := fun k ↦ ((f k 0, p k 0) : Pair)
  obtain ⟨U, hU⟩ :
    ∃ U : ℕ → ℝ → State,
      ∀ k,
        U k 0 = liftPair (x k) + phaseSeed ∧
          (∀ t ∈ Icc 0 L, HasDerivAt (U k) (coefficient A (ρ k t) (U k t)) t) ∧
            Q k (liftPair (x k) + phaseSeed) = U k L := by
    have hh (k : ℕ) := hPQ k (liftPair (x k) + phaseSeed)
    choose U hU0 hUd _ hUQ using hh
    exact ⟨U, fun k ↦ ⟨hU0 k, hUd k, hUQ k⟩⟩
  have hsame (k : ℕ) :=
    physical_matches_native n (hρ k).continuousOn (hfp k).1 (hU k).1 (hU k).2.1
  have hx (k : ℕ) : pair (Q k (liftPair (x k) + phaseSeed)) = Cell.phase n L • x k := by
    rw [(hU k).2.2, hsame k ⟨hL.le, le_rfl⟩]
    exact Prod.ext (hfp k).2.1 (hfp k).2.2
  obtain ⟨hxlim, hxread⟩ :=
    native_boundary_pairs_tendsto hQ (atom_mismatch_isUnit n hm hL hu) hx
  have hf0 : Tendsto (fun k ↦ f k 0) atTop (𝓝 (Cell.atomicResponse n m L u)) := by
    have hproj := continuous_fst.tendsto _ |>.comp hxlim
    rw [atom_boundary_readback n hm hL hu hxread] at hproj
    exact hproj
  have hUnorm :
    Tendsto (fun k ↦ ‖U k 0‖) atTop
      (𝓝
        ‖liftPair
              (Ring.inverse (mismatch (Cell.phase n L) (atomMap n m L u))
                (-(pair (atomMap n m L u phaseSeed)))) +
            phaseSeed‖) := by
    have hU0 (k : ℕ) := (hU k).1
    simp only [hU0]
    have hc : Continuous (fun z : Pair ↦ ‖liftPair z + phaseSeed‖) := by fun_prop
    exact (hc.tendsto _).comp hxlim
  let S := pulseFactor L
  let C := pulseRate m (Cell.drift m L u) 0 n L
  let V := fun k ↦ S * ‖U k 0‖ * Real.exp (C * L)
  have hV :=
    ((tendsto_const_nhds (x := S)).mul hUnorm).mul
      (tendsto_const_nhds (x := Real.exp (C * L)))
  have hBleft :=
    (tendsto_const_nhds (x := L)).mul
      ((((tendsto_const_nhds (x := C)).mul hV).add
            (hf0.norm.mul (tendsto_const_nhds (x := (n : ℝ))))).mul
        hδ0)
  have hBright := (hr0.mul ((tendsto_const_nhds (x := L)).sub hδ0)).mul (hV.add hf0.norm)
  have hbound :
    Tendsto
      (fun k ↦
        L⁻¹ * (L * ((C * V k + ‖f k 0‖ * n) * δ k) + (r k * (L - δ k)) * (V k + ‖f k 0‖)))
      atTop (𝓝 0) := by
    simpa only [V, mul_zero, zero_mul, add_zero, sub_zero] using
      (tendsto_const_nhds (x := L⁻¹)).mul (hBleft.add hBright)
  have hE : Tendsto (fun k ↦ observable n L (ρ k) (f k) - f k 0) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound
    exact
      observable_error hL (hδ k) (fun t ht ↦ (hρpos k t ht).le) (hρ k).continuousOn
        (hρright k) (hmass k) (hq0 k) (fun t _ ↦ hqder k t) (hqbound k) (hU k).2.1
        (fun t ht ↦ (congrArg Prod.fst (hsame k ht)).symm)
  refine ⟨f, p, hfp, ?_⟩
  simpa only [zero_add, sub_add_cancel] using hE.add hf0

end C201.AppendixB.SmoothCell
