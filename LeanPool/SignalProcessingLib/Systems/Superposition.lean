/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.Gain
public import Mathlib.Analysis.Complex.Basic

/-!
# Superposition and time-dependent coefficients

Linearity uses the scalar field of the samples. Real projection provides an additive
system that fails homogeneity over complex scalars. Adding a bias changes linearity
even when differences of responses are linear in differences of inputs.
-/

@[expose] public section

namespace SignalProcessingLib

variable {T K : Type*}

section Superposition

variable [Semiring K] {S : System T K}

theorem Linear.map_zero (h : Linear S) : S 0 = 0 := by
  simpa using h 0 0 0 0

theorem Linear.map_add (h : Linear S) (x y : Signal T K) : S (x + y) = S x + S y := by
  simpa using h 1 1 x y

theorem Linear.map_smul (h : Linear S) (a : K) (x : Signal T K) : S (a • x) = a • S x := by
  simpa using h a 0 x 0

theorem linear_iff_add_homogeneous :
    Linear S ↔ (∀ x y, S (x + y) = S x + S y) ∧ (∀ (a : K) x, S (a • x) = a • S x) := by
  refine ⟨fun h => ⟨h.map_add, h.map_smul⟩, ?_⟩
  rintro ⟨ha, hs⟩ a b x y
  rw [ha, hs, hs]

/-- Finite superposition, without any continuity hypothesis on the system. -/
theorem Linear.map_sum {ι : Type*} (h : Linear S) (s : Finset ι) (x : ι → Signal T K) :
    S (∑ i ∈ s, x i) = ∑ i ∈ s, S (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, h.map_add, ih]

end Superposition

/-- Any input period is inherited by a time-invariant output. The output may
have a smaller fundamental period, or be constant. -/
theorem TimeInvariant.periodic [AddCommGroup T] {S : System T K} (h : TimeInvariant S)
    {x : Signal T K} {p : T} (hp : Function.Periodic x p) : Function.Periodic (S x) p := by
  rw [periodic_iff_shift_eq, ← h, (periodic_iff_shift_eq x p).mp hp]

/-- Multiplication by a prescribed time-dependent coefficient. -/
def multiplier [Mul K] (g : Signal T K) : System T K := fun x t => g t * x t

theorem memoryless_multiplier [Mul K] (g : Signal T K) : Memoryless (multiplier g) :=
  fun _ _ t he => congrArg (g t * ·) he

theorem linear_multiplier [CommSemiring K] (g : Signal T K) : Linear (multiplier g) := by
  intro a b x y
  funext t
  simp only [multiplier, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem timeInvariant_multiplier_iff [AddGroup T] [MulOneClass K] (g : Signal T K) :
    TimeInvariant (multiplier g) ↔ ∀ t, g t = g 0 := by
  constructor
  · intro h t
    simpa [multiplier, shift] using congrFun (h t 1) t
  · intro h d x
    funext t
    simp only [shift, multiplier, h t, h (t - d)]

theorem biboStable_multiplier_iff [NormedField K] (g : Signal T K) :
    BIBOStable (multiplier g) ↔ AmplitudeBounded g := by
  constructor
  · intro h
    have he : multiplier g 1 = g := by funext t; simp [multiplier]
    rw [← he]
    exact h 1 ⟨1, zero_le_one, fun _ => by simp⟩
  · rintro ⟨A, hA, hg⟩ x ⟨B, hB, hx⟩
    refine ⟨A * B, mul_nonneg hA hB, fun t => ?_⟩
    rw [multiplier, norm_mul]
    exact mul_le_mul (hg t) (hx t) (norm_nonneg _) hA

/-- The bounded constant input one witnesses instability of a ramp multiplier. -/
theorem not_biboStable_ramp : ¬ BIBOStable (multiplier (fun t : ℝ => t)) := by
  rw [biboStable_multiplier_iff]
  rintro ⟨B, _, h⟩
  have he := h (B + 1)
  rw [Real.norm_eq_abs] at he
  exact (lt_add_one B).not_ge ((le_abs_self _).trans he)

theorem not_timeInvariant_discrete_ramp :
    ¬ TimeInvariant (multiplier (fun n : ℤ => (n : ℝ))) := by
  rw [timeInvariant_multiplier_iff]
  intro h
  norm_num at h
  exact one_ne_zero (h 1)

/-- An affine gain with an output offset. -/
def biasedGain [Mul K] [Add K] (a b : K) : System T K := fun x t => a * x t + b

theorem linear_biasedGain_iff [CommSemiring K] [Nonempty T] (a b : K) :
    Linear (biasedGain a b : System T K) ↔ b = 0 := by
  constructor
  · intro h
    obtain ⟨t⟩ := ‹Nonempty T›
    simpa [biasedGain] using congrFun h.map_zero t
  · rintro rfl
    have he : (biasedGain a 0 : System T K) = gain a := by
      funext x t
      simp [biasedGain, gain]
    rw [he]
    exact linear_gain _

theorem biasedGain_difference [Ring K] (a b : K) (x y : Signal T K) :
    biasedGain a b x - biasedGain a b y = gain a (x - y) := by
  funext t
  simp [biasedGain, gain, mul_sub]

noncomputable section

/-- The real projection, viewed as a complex signal with zero imaginary part. -/
def realProjection : System T ℂ := fun x t => ((x t).re : ℂ)

theorem realProjection_add (x y : Signal T ℂ) :
    realProjection (x + y) = realProjection x + realProjection y := by
  funext t
  simp [realProjection]

theorem realProjection_real_smul (a : ℝ) (x : Signal T ℂ) :
    realProjection (a • x) = a • realProjection x := by
  funext t
  simp [realProjection, Complex.real_smul]

theorem not_linear_realProjection [Nonempty T] : ¬ Linear (realProjection : System T ℂ) := by
  intro h
  obtain ⟨t⟩ := ‹Nonempty T›
  have he := congrFun (h.map_smul Complex.I 1) t
  simp [realProjection] at he
  exact Complex.I_ne_zero he.symm

end

end SignalProcessingLib
