/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call27ScalarVariation
public import LeanPool.C173.C173PalomarModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! Apply the deterministic variation formula to the actual native
harmonic trajectory and a deterministic spatial eigenmode. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace C173.Call27

variable {ι : Type*} [Fintype ι]

/-- Scalar spatial projection with weights v, without any restandardization
of the accepted physical state or additive signal. -/
def linearMode (v x : ι → ℝ) : ℝ := ∑ i, v i * x i

private theorem linearMode_continuous (v : ι → ℝ) : Continuous (linearMode v) := by
  unfold linearMode
  exact continuous_finsetSum _ (fun i _ ↦ continuous_const.mul (continuous_apply i))

private theorem linearMode_add (v x y : ι → ℝ) :
    linearMode v (x + y) = linearMode v x + linearMode v y := by
  simp only [linearMode, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem linearMode_harmonic_drift (v : ι → ℝ) (K : ι → ι → ℝ) («λ» : ℝ)
    (hK : ∀ j, (∑ i, v i * K i j) = «λ» * v j) (x : ι → ℝ) :
    linearMode v (fun i ↦ Pathwise.drift K 0 0 x i) = -(«λ» * linearMode v x) := by
  classical
  simp only [linearMode, Pathwise.drift, Pi.zero_apply, zero_mul, sub_zero, mul_neg,
    Finset.sum_neg_distrib]
  congr 1
  calc
    (∑ i, v i * ∑ j, K i j * x j) = ∑ i, ∑ j, (v i * K i j) * x j := by
      simp_rw [Finset.mul_sum, mul_assoc]
    _ = ∑ j, ∑ i, (v i * K i j) * x j := Finset.sum_comm
    _ = ∑ j, «λ» * (v j * x j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, hK, mul_assoc]
    _ = _ := (Finset.mul_sum _ _ _).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {K : ι → ι → ℝ} {T : ℝ}

/-- The accepted native harmonic shifted equation projected onto a left
eigenmode. The identity is simultaneous over the physical time window. -/
theorem ae_native_mode_shift_integral (path : GibbsQuarticPath P K 0 0 T)
    (v : ι → ℝ) («λ» : ℝ) (hK : ∀ j, (∑ i, v i * K i j) = «λ» * v j)
    {H : ℝ} (hH : 0 < H) :
    ∀ᵐ w ∂P,
      let z := fun s ↦ linearMode v (path.shifted w s)
      let b := fun s ↦ linearMode v (additiveNoise path.noise T w s)
      ContinuousOn z (Icc 0 H) ∧ ContinuousOn b (Icc 0 H) ∧
        ∀ t ∈ Icc (0 : ℝ) H, z t = z 0 - ∫ s in 0..t, «λ» * (z s + b s) := by
  filter_upwards [path.pathwise H hH] with w hw
  let z := fun s ↦ linearMode v (path.shifted w s)
  let b := fun s ↦ linearMode v (additiveNoise path.noise T w s)
  change ContinuousOn z (Icc 0 H) ∧ ContinuousOn b (Icc 0 H) ∧ _
  have hzs : ContinuousOn (path.shifted w) (Icc 0 H) := by
    apply continuousOn_pi.mpr
    intro i s hs
    exact (hw.2 s hs i).continuousAt.continuousWithinAt
  have hz : ContinuousOn z (Icc 0 H) := (linearMode_continuous v).comp_continuousOn hzs
  have hb : ContinuousOn b (Icc 0 H) := (linearMode_continuous v).comp_continuousOn hw.1
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) H) :
      HasDerivAt z (-(«λ» * (z s + b s))) s := by
    have hsum : HasDerivAt z
        (linearMode v (fun i ↦ Pathwise.drift K 0 0
          (path.shifted w s + additiveNoise path.noise T w s) i)) s := by
      exact HasDerivAt.fun_sum fun i _ ↦ (hw.2 s hs i).const_mul (v i)
    exact hsum.congr_deriv (by rw [linearMode_harmonic_drift v K «λ» hK, linearMode_add])
  refine ⟨hz, hb, ?_⟩
  intro t ht
  have hs : Icc (0 : ℝ) t ⊆ Icc 0 H := fun _ h ↦ ⟨h.1, h.2.trans ht.2⟩
  have hc : ContinuousOn (fun s ↦ «λ» * (z s + b s)) (Icc 0 t) :=
    continuous_const.continuousOn.mul ((hz.add hb).mono hs)
  have hFTC : (∫ s in 0..t, -(«λ» * (z s + b s))) = z t - z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hz.mono hs)
      (fun s hs' ↦ hd s (hs ⟨hs'.1.le, hs'.2.le⟩)) (hc.neg.intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_neg] at hFTC
  calc
    z t = (z t - z 0) + z 0 := by ring
    _ = _ := by rw [← hFTC]; ring

/-- Variation of constants on the actual native harmonic state. The
noise has already been scaled by the accepted sqrt(2T) additiveNoise;
the omitted initial-noise term vanishes by the actual Brownian start. -/
theorem ae_native_mode_variation (path : GibbsQuarticPath P K 0 0 T)
    (v : ι → ℝ) («λ» : ℝ) (hK : ∀ j, (∑ i, v i * K i j) = «λ» * v j)
    {H : ℝ} (hH : 0 < H) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc (0 : ℝ) H,
      linearMode v (path.state t w) =
        Real.exp (-«λ» * t) * linearMode v (path.state 0 w) +
        linearMode v (additiveNoise path.noise T w t) -
        ∫ s in 0..t, «λ» * sourceKernel «λ» t s *
          linearMode v (additiveNoise path.noise T w s) := by
  have h0 : ∀ᵐ w ∂P, ∀ i, path.noise i 0 w = 0 :=
    ae_all_iff.mpr (fun i ↦ (path.brownian i).eval_zero_ae_eq_zero)
  filter_upwards [ae_native_mode_shift_integral path v «λ» hK hH, h0] with w hw hw0
  intro t ht
  let z := fun s ↦ linearMode v (path.shifted w s)
  let b := fun s ↦ linearMode v (additiveNoise path.noise T w s)
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 H := fun _ h ↦ ⟨h.1, h.2.trans ht.2⟩
  have hb0 : b 0 = 0 := by simp [b, linearMode, additiveNoise, hw0]
  have he := scalar_mode_state_of_shift_integral (z := z) (b := b) ht.1
    (hw.1.mono hsub) (hw.2.1.mono hsub)
    (fun s hs ↦ hw.2.2 s (hsub hs))
  have hstate (s : ℝ) : linearMode v (path.state s w) = z s + b s :=
    linearMode_add _ _ _
  rw [hstate t, hstate 0]
  change z t + b t = _ + b t - ∫ s in 0..t, «λ» * sourceKernel «λ» t s * b s
  simpa only [hb0, add_zero, mul_zero, sub_zero] using he

end C173.Call27
