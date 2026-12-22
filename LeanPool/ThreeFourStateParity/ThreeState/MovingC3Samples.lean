/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.MovingC3Transfer

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedPhysicalAnalytic

/-! # Actual physical C.7 formula and transferred sample identities -/

@[expose] public section

noncomputable section
open Matrix Set Filter Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.MovingC3
open C153.FastPairC6 C153.BoundedLostMass C153.BoundedPhysical C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState

/-- The matrix unit occupying the first slow diagonal. -/
def axis00 : Mat := Matrix.single 0 0 (1:ℂ)

theorem movingMetric_diagonal (x : ParityInput) (hσ : paritySigma x = 1 ∨ paritySigma x = -1) :
    movingMetric x = Matrix.diagonal ![1+(parityEta x : ℂ),1] := by
  ext i j
  have hh : movingMetric x i j = (1 : Mat) i j + signedU x i*signedV x j := rfl
  rw [hh]
  rcases hσ with hs|hs <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.one_apply,Matrix.diagonal_apply,signedU,signedV,hs]

theorem movingMetric_inv (x : ParityInput) (hσ : paritySigma x = 1 ∨ paritySigma x = -1)
    (hη : 0 ≤ parityEta x) :
    (movingMetric x)⁻¹ = Matrix.diagonal ![(1+(parityEta x : ℂ))⁻¹,1] := by
  have hp : (1+(parityEta x : ℂ)) ≠ 0 := by
    intro he
    have he' := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at he'
    linarith
  rw [movingMetric_diagonal x hσ]
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply,Matrix.one_apply,hp]

theorem moving_G_entry (x : ParityInput) (hσ : paritySigma x = 1 ∨ paritySigma x = -1)
    (hη : 0 ≤ parityEta x) (b : ℂ) (i j : Fin 2) :
    movingGenerator x b i j = ![(1+(parityEta x : ℂ))⁻¹,1] i * movingCenter x b i j := by
  change ((movingMetric x)⁻¹ * movingCenter x b) i j = _
  rw [movingMetric_inv x hσ hη, Matrix.diagonal_mul]

/-- The exact C.7 slow generator updates only its first diagonal by f/(1+η). -/
theorem moving_G_rank_one (x : ParityInput) (hσ : paritySigma x = 1 ∨ paritySigma x = -1)
    (hη : 0 ≤ parityEta x) (b : ℂ) :
    movingGenerator x b = movingGenerator x 0 + (b/(1+(parityEta x : ℂ))) • axis00 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, moving_G_entry x hσ hη]
  fin_cases i <;> fin_cases j <;>
    norm_num [movingCenter,axis00,Matrix.single_apply,div_eq_mul_inv, mul_comm, add_mul, mul_add]

theorem moving_observation_real (x : ParityInput) (i : Fin 2) :
    (movingObservation x i).im = 0 := by
  rw [moving_signed_observation]
  fin_cases i <;> norm_num

theorem moving_entrance_real (x : ParityInput) (hσ : paritySigma x = 1 ∨ paritySigma x = -1)
    (hη : 0 ≤ parityEta x) (i : Fin 2) : (movingEntrance x i).im = 0 := by
  rw [moving_signed_entrance,movingMetric_inv x hσ hη,Matrix.mulVec_diagonal]
  fin_cases i <;>
    norm_num [← Complex.ofReal_add, ← Complex.ofReal_inv, ← Complex.ofReal_mul]

theorem moving_G0_real (x : ParityInput) (hσ : paritySigma x = 1 ∨ paritySigma x = -1)
    (hη : 0 ≤ parityEta x) (i j : Fin 2) : (movingGenerator x 0 i j).im = 0 := by
  rw [moving_G_entry x hσ hη]
  fin_cases i <;> fin_cases j <;>
    norm_num [movingCenter,parityCenter,← Complex.ofReal_add,
      ← Complex.ofReal_inv,← Complex.ofReal_mul]

/-- Pointwise convergence of positive integer-time observations along the moving frequencies. -/
def actualMovingSamples (m : ℕ → PhysicalThree) (s : ℕ → ℝ) (x : ParityInput) (F : ℂ → ℂ) : Prop :=
  ∀ (y : ℝ) (n : ℕ), 0 < n →
    Tendsto (fun k => (m k).endpoint (movingPoint (s k) (y : ℂ)) n) atTop
      (𝓝 (sample (movingObservation x) (movingEntrance x) (movingGenerator x (F y)) n))

theorem actual_drift_samples (m : ℕ → PhysicalThree) (K ε : ℝ) (x : ParityInput)
    (he : ParityLimits m x) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop)
    (hh : Tendsto (fun k => harmonicMass (m k)) atTop atTop)
    (hd : Tendsto (fun k => |imbalance (m k)| / Real.sqrt (harmonicMass (m k))) atTop atTop)
    (hsign : ∀ᶠ k in atTop, imbalance (m k) = ε * |imbalance (m k)|) :
    actualMovingSamples m (fun k => driftScale (m k)) x (fun y => (ε:ℂ)*Complex.I*y) := by
  intro y n hn
  have ht : 0 < (n : ℝ) := by exact_mod_cast hn
  simpa only [physicalEndpoint_nat, Nat.cast_smul_eq_nsmul ℝ, sample, observe] using
    actual_drift_C5 m K ε x he h hd₂ hh hd hsign y (n:ℝ) ht

theorem actual_diffusion_samples (m : ℕ → PhysicalThree) (K b : ℝ) (x : ParityInput)
    (he : ParityLimits m x) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop)
    (hh : Tendsto (fun k => harmonicMass (m k)) atTop atTop)
    (hb : Tendsto (fun k => imbalance (m k) / Real.sqrt (harmonicMass (m k))) atTop (𝓝 b)) :
    actualMovingSamples m (fun k => diffusionScale (m k)) x
      (fun y => 2*Complex.I*(b:ℂ)*y-2*y^2) := by
  intro y n hn
  have ht : 0 < (n : ℝ) := by exact_mod_cast hn
  simpa only [physicalEndpoint_nat, Nat.cast_smul_eq_nsmul ℝ, sample, observe] using
    actual_diffusion_C5 m K b x he h hd₂ hh hb y (n:ℝ) ht

theorem moving_exact_samples_of_defect (m : ℕ → PhysicalThree) (s : ℕ → ℝ) (x : ParityInput)
  (F : ℂ → ℂ)
    (hl : actualMovingSamples m s x F) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hdef : ∀ k z, ‖z‖ = 1 → sampleDefect (m k) z ≤ δ k) (y : ℝ) :
    ∀ n : ℕ, n = 2 ∨ n = 3 →
      sample (movingObservation x) (movingEntrance x) (movingGenerator x (F y)) n =
      sample (movingObservation x) (movingEntrance x) (movingGenerator x (F y)) 1 ^ n := by
  intro n hn
  have h₁ := hl y 1 (by norm_num)
  have hN := hl y n (by omega)
  have hnlim := (hN.sub (h₁.pow n)).norm
  have hnorm (k : ℕ) :
      ‖(m k).endpoint (movingPoint (s k) (y:ℂ)) n -
        (m k).endpoint (movingPoint (s k) (y:ℂ)) 1 ^ n‖ ≤ δ k := by
    apply le_trans _ (hdef k _ (movingPoint_norm_real (s k) y))
    unfold sampleDefect
    rcases hn with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' hnlim hδ hnorm))

theorem moving_zero_parity_negative (m : ℕ → PhysicalThree) (s : ℕ → ℝ) (x : ParityInput)
    (F : ℂ → ℂ) (hF : F 0 = 0) (hl : actualMovingSamples m s x F)
    (r : ℝ) (hr : 0 < r) (hpar : ∀ k, ((m k).endpoint (-1) 1).re ≤ -r) :
    (sample (movingObservation x) (movingEntrance x) (movingGenerator x 0) 1).re < 0 := by
  have h := hl 0 1 (by norm_num)
  simp only [Complex.ofReal_zero,movingPoint_zero,hF] at h
  have h₁ : Tendsto (fun k => ((m k).endpoint (-1) 1).re) atTop
      (𝓝 (sample (movingObservation x) (movingEntrance x) (movingGenerator x 0) 1).re) :=
    (Complex.continuous_re.tendsto _).comp h
  exact (le_of_tendsto' h₁ hpar).trans_lt (neg_lt_zero.mpr hr)

end C153.MovingC3
