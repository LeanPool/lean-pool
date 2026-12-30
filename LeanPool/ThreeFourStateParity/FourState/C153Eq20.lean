/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153JointPhysical
/-! # Normalized physical probability laws and the exact uniform estimate (20) -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.FastDefect

open IntegerSmoothing FastSmoothing SlowParity

/-- A real integer mass is a probability law precisely when it is
nonnegative and its absolutely summable total is one. -/
def IsProbabilityMass (f : Mass) : Prop :=
  (∀ x : ℤ, 0 ≤ f x) ∧ totalLinear f = 1

theorem fourier_one_eq_total (f : Mass) :
    massFourier 1 (norm_one : ‖(1 : ℂ)‖ = 1) f = (totalLinear f : ℂ) := by
  have he : Summable (fun x : ℤ ↦ f x) := (hasSum_norm_mass f).summable.of_norm
  change (∑' x : ℤ, (f x : ℂ) * (1 : ℂ) ^ x) = _
  simp only [one_zpow, mul_one, totalLinear_apply]
  exact (Complex.ofRealCLM.map_tsum he).symm

theorem total_conv (f g : Mass) : totalLinear (conv f g) = totalLinear f * totalLinear g := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← fourier_one_eq_total, ← fourier_one_eq_total, ← fourier_one_eq_total]
  exact fourier_conv (norm_one : ‖(1 : ℂ)‖ = 1) f g

theorem IsProbabilityMass.conv {f g : Mass} (hf : IsProbabilityMass f) (hg : IsProbabilityMass g) :
    IsProbabilityMass (IntegerSmoothing.conv f g) := by
  refine ⟨?_, by rw [total_conv, hf.2, hg.2, mul_one]⟩
  intro x
  rw [conv_apply]
  exact tsum_nonneg fun a ↦ mul_nonneg (hf.1 _) (hg.1 _)

theorem atom_isProbabilityMass (a : ℤ) : IsProbabilityMass (atom a) := by
  refine ⟨fun x ↦ ?_, total_atom a⟩
  rw [atom_apply]
  split_ifs <;> norm_num

theorem atCount_isProbabilityMass (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMass (atCount n p) := by
  constructor
  · intro x
    simp only [atCount, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (independentWeight_nonneg hp hp₁ _)
      ((atom_isProbabilityMass _).1 x)
  · simp only [atCount, map_sum, map_smul, total_atom, smul_eq_mul, mul_one, sum_independentWeight]

theorem poissonReset_isProbabilityMass (r : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMass (poissonReset r p) := by
  have h := poissonMix_hasSum r (fun n ↦ norm_atCount_le n hp hp₁)
  constructor
  · intro x
    let E := lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 1 x
    have he := h.mapL E
    change HasSum (fun n ↦ poissonNat r n * atCount n p x) (poissonReset r p x) at he
    rw [← he.tsum_eq]
    exact tsum_nonneg fun n ↦ mul_nonneg (poissonNat_nonneg _ _)
      ((atCount_isProbabilityMass n hp hp₁).1 x)
  · have ht := h.mapL totalLinear
    have hs : HasSum (fun n ↦ poissonNat r n) (totalLinear (poissonReset r p)) := by
      change HasSum (fun n ↦ poissonNat r n) (totalLinear (poissonMix r (atCount · p)))
      simpa only [map_smul, (atCount_isProbabilityMass _ hp hp₁).2, smul_eq_mul, mul_one] using ht
    exact hs.unique (poissonNat_hasSum r)

theorem jointLaw_isProbabilityMass {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) :
    IsProbabilityMass (jointLaw s t) := by
  have hp : 0 ≤ familyP s := by rw [familyP_eq hs]; positivity
  have hp₁ : familyP s ≤ 1 := by
    rw [familyP_eq hs]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hm : IsProbabilityMass (slowLaw t) := by
    rw [slowLaw, ← PathLaw.pushMass_poisson]
    exact ⟨pathMass_nonneg _ , total_pathMass _⟩
  exact hm.conv (poissonReset_isProbabilityMass ((s + s ^ 3) * t) hp hp₁)

theorem convPower_isProbabilityMass {f : Mass} (h : IsProbabilityMass f) (n : ℕ) :
    IsProbabilityMass (convPower f n) := by
  induction n with
  | zero => exact atom_isProbabilityMass 0
  | succ n ih => exact ih.conv h

/-- Supremum of the integer-time total-variation errors against convolution powers. -/
def uniformTV (μ : ℝ≥0 → ℝ≥0 → Mass) (s : ℝ≥0) : ℝ :=
  sSup (Set.range fun n : {k : ℕ // 2 ≤ k} ↦
    tv (μ s (n.val : ℝ≥0)) (convPower (μ s 1) n.val))

/-- The manuscript's uniform integer-time total-variation error (E(s)). -/
def E (s : ℝ≥0) : ℝ := uniformTV jointLaw s

/-- The exact uniform estimate (20) for the explicitly realized (22) process.
This does not assert Theorem 6's sharp order or its winding, parity or gap
conclusions. -/
theorem theorem6_upper_eq20 {s : ℝ≥0} (hs : 6 ≤ s) :
    E s ≤ (5 * Real.pi / 16 + 15 / 32) / (s : ℝ) +
      24 * Real.exp Real.pi / ((1 + Real.pi / 2) * (s : ℝ) ^ 2) := by
  unfold E uniformTV
  apply csSup_le
  · exact ⟨_, ⟨⟨2, le_rfl⟩, rfl⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact D8_total_variation_upper hs n.val n.property

end C153.FastDefect
