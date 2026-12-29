/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumRecurrence.InfinitePhase

/-! # Uniform periodic sampling of the infinite Brillouin torus -/

@[expose] public section

open Complex LeanEinstein.V37Substrate Ehrenfest C19SpeedLimit C19Core.CoarseGraining
open MeasureTheory Filter Set
open scoped Ehrenfest Topology

namespace C19Recurrence

noncomputable section

/-- Grid measured in turns, with the same mode labels as the periodic packet. -/
def torusSample (L : ℕ) (x : PeriodicCubicSite L) : Torus :=
  toTorus fun i => ((x i).val : ℝ) / L

private theorem torusSample_add (L : ℕ) [NeZero L] (a b : PeriodicCubicSite L) :
    torusSample L (a + b) = torusSample L a + torusSample L b := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  funext i
  change (((((a i + b i).val : ℕ) : ℝ) / L : ℝ) : UnitAddCircle) =
    (((((a i).val : ℕ) : ℝ) / L : ℝ) : UnitAddCircle) +
    (((((b i).val : ℕ) : ℝ) / L : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_add, ← add_div, ← Nat.cast_add]
  by_cases h : (a i).val + (b i).val < L
  · rw [ZMod.val_add_of_lt h]
  · have h' := ZMod.val_add_val_of_le (a := a i) (b := b i) (Nat.le_of_not_gt h)
    have hc := congrArg (fun n : ℕ => (n : ℝ)) h'
    push_cast at hc
    rw [Nat.cast_add, hc, add_div, div_self hL]
    exact (AddCircle.coe_add_period (p := (1 : ℝ)) _).symm

/-- Every torus shift is a grid translation plus a residual of sup norm at
most one grid cell in real lifted coordinates. -/
theorem torusSample_cover (L : ℕ) [NeZero L] (y : Torus) :
    ∃ a : PeriodicCubicSite L, ∃ v : Fin 3 → ℝ,
      ‖v‖ ≤ 1 / (L : ℝ) ∧ y = torusSample L a + toTorus v := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  let u (i : Fin 3) : ℝ := (AddCircle.equivIco 1 0 (y i)).val
  have hu (i : Fin 3) : 0 ≤ u i ∧ u i < 1 := by
    simpa [u] using (AddCircle.equivIco 1 0 (y i)).property
  let m (i : Fin 3) := ⌊(L : ℝ) * u i⌋₊
  have hm (i) : m i < L := by
    exact (Nat.floor_lt (mul_nonneg hL.le (hu i).1)).2
      (by nlinarith [mul_pos hL (sub_pos.2 (hu i).2)])
  let a : PeriodicCubicSite L := fun i => m i
  let v (i : Fin 3) : ℝ := u i - (m i : ℝ) / L
  refine ⟨a, v, ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hlo := Nat.floor_le (mul_nonneg hL.le (hu i).1)
    have hhi := Nat.lt_floor_add_one ((L : ℝ) * u i)
    have hv : 0 ≤ v i := by
      dsimp [v]
      apply sub_nonneg.2
      apply (div_le_iff₀ hL).2
      simpa [m, mul_comm] using hlo
    rw [Real.norm_of_nonneg hv]
    dsimp [v]
    apply (le_div_iff₀ hL).2
    rw [sub_mul, div_mul_cancel₀ _ hL.ne']
    dsimp [m]
    nlinarith
  · funext i
    change y i = ((((a i).val : ℝ) / (L : ℝ) : ℝ) : UnitAddCircle) + (v i : UnitAddCircle)
    rw [ZMod.val_natCast_of_lt (hm i), ← AddCircle.coe_add]
    have he : (m i : ℝ) / L + v i = u i := by dsimp [v]; ring
    rw [he]
    exact AddCircle.coe_equivIco.symm

/-- Uniform grid average, viewed as the integral of a finite orbit. -/
def gridAverage (L : ℕ) [NeZero L] (f : Torus → ℂ) (v : Torus) : ℂ :=
  (Fintype.card (PeriodicCubicSite L) : ℂ)⁻¹ *
    ∑ x : PeriodicCubicSite L, f (torusSample L x + v)

private theorem gridAverage_translate (L : ℕ) [NeZero L] (f : Torus → ℂ)
    (a : PeriodicCubicSite L) (v : Torus) :
    gridAverage L f (torusSample L a + v) = gridAverage L f v := by
  unfold gridAverage
  congr 1
  simp_rw [← add_assoc, ← torusSample_add]
  exact Equiv.sum_comp (Equiv.addRight a) (fun x => f (torusSample L x + v))

private theorem gridAverage_integral (L : ℕ) [NeZero L] {f : Torus → ℂ}
    (hf : Continuous f) : (∫ y, gridAverage L f y) = ∫ y, f y := by
  unfold gridAverage
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_add_left_eq_self f]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact_mod_cast Fintype.card_ne_zero
  · intro x _
    apply continuous_integrable
    apply hf.comp
    exact continuous_const.add (continuous_id : Continuous (fun y : Torus => y))

/-- Uniform grid quadrature converges for every continuous function on the
Brillouin torus. The proof bounds all translations of the average uniformly,
then integrates over Haar measure. -/
theorem torus_grid_tendsto {f : Torus → ℂ} (hf : Continuous f) :
    Tendsto (fun N : ℕ => gridAverage (N + 1) f 0) atTop (𝓝 (∫ y, f y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hf)
    (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hd⟩ := hu
  have hc : Continuous (toTorus : (Fin 3 → ℝ) → Torus) :=
    continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)
  obtain ⟨r, hr, hsmall⟩ := Metric.continuousAt_iff.1 hc.continuousAt δ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
  refine ⟨M, fun N hN => ?_⟩
  have hL : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN' : 1 / r < ((N + 1 : ℕ) : ℝ) := hM.trans_le (by exact_mod_cast hN.trans (Nat.le_succ N))
  have hNL : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) < r := by rwa [div_lt_iff₀ hL, mul_comm, ← div_lt_iff₀ hr]
  let G := gridAverage (N + 1) f
  have hin (y : Torus) : ‖G 0 - G y‖ ≤ ε / 2 := by
    obtain ⟨a, v, hv, rfl⟩ := torusSample_cover (N + 1) y
    rw [show G (torusSample (N + 1) a + toTorus v) = G (toTorus v) from
      gridAverage_translate (N + 1) f a _]
    have hz : toTorus (0 : Fin 3 → ℝ) = 0 := by ext i; simp [toTorus]
    have hvs : ‖toTorus v‖ < δ := by
      have hh := hsmall (show dist v 0 < r by rw [dist_zero_right]; exact hv.trans_lt hNL)
      rwa [hz, dist_zero_right] at hh
    change ‖gridAverage (N + 1) f 0 - gridAverage (N + 1) f (toTorus v)‖ ≤ _
    unfold gridAverage
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
    set K := Fintype.card (PeriodicCubicSite (N + 1))
    have hK : (0 : ℝ) < K := by exact_mod_cast Fintype.card_pos
    rw [norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (K : ℝ)⁻¹ * ∑ x : PeriodicCubicSite (N + 1),
          ‖f (torusSample (N + 1) x + 0) - f (torusSample (N + 1) x + toTorus v)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (K : ℝ)⁻¹ * ∑ _x : PeriodicCubicSite (N + 1), ε / 2 := by
        gcongr with x
        rw [← dist_eq_norm]
        apply (hd ?_).le
        rw [dist_add_left, dist_zero_left]
        exact hvs
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                      inv_mul_cancel₀ hK.ne', one_mul]
  have hG : Continuous G := by
    unfold G gridAverage
    apply continuous_const.mul
    apply continuous_finsetSum
    intro x _
    apply hf.comp
    exact continuous_const.add (continuous_id : Continuous (fun y : Torus => y))
  rw [← gridAverage_integral (N + 1) hf, dist_eq_norm]
  change ‖G 0 - ∫ y, G y‖ < _
  have hI := norm_integral_le_of_norm_le_const (μ := (volume : Measure Torus))
    (Eventually.of_forall hin)
  rw [integral_sub (integrable_const (G 0)) (continuous_integrable hG), integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_one] at hI
  exact hI.trans_lt (by linarith)

end
end C19Recurrence
