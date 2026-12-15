/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Birkhoff

/-!
# Two-sided Birkhoff averages of a measurable equivalence

For a measure-preserving measurable equivalence `T` of a finite measure space and an integrable
`f`, the symmetric averages `(2r+1)⁻¹ ∑_{|i| ≤ r} f (T^i x)` (integer powers of `T`, taken in the
permutation group `Equiv.Perm α`) converge almost everywhere to the conditional expectation of `f`
on the `T`-invariant σ-algebra, and to `∫ f` if `T` is ergodic.

The symmetric sum is the sum of the forward Birkhoff sum of `T` and of `T.symm` minus `f x`; both
one-sided averages converge by Birkhoff's theorem, and `T` and `T.symm` have the same invariant
sets.
-/

public section

namespace AhlbergHoffman

open MeasureTheory Filter Topology Set

/-- A symmetric sum over `[-r, r]` is a forward sum plus a backward sum, minus the middle term. -/
theorem sum_Icc_neg_add {M : Type*} [AddCommMonoid M] (g : ℤ → M) (r : ℕ) :
    (∑ i ∈ Finset.Icc (-(r : ℤ)) r, g i) + g 0 =
      (∑ k ∈ Finset.range (r + 1), g k) + ∑ k ∈ Finset.range (r + 1), g (-(k : ℤ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
        insert (-((r : ℤ) + 1)) (insert ((r : ℤ) + 1) (Finset.Icc (-(r : ℤ)) r)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have h1 : ((r : ℤ) + 1) ∉ Finset.Icc (-(r : ℤ)) r := by simp
    have h2 : -((r : ℤ) + 1) ∉ insert ((r : ℤ) + 1) (Finset.Icc (-(r : ℤ)) r) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert h2, Finset.sum_insert h1, Finset.sum_range_succ,
      Finset.sum_range_succ (fun k : ℕ ↦ g (-(k : ℤ)))]
    push_cast
    rw [← add_assoc, ← add_assoc]
    calc g (-((r : ℤ) + 1)) + g ((r : ℤ) + 1) + ∑ i ∈ Finset.Icc (-(r : ℤ)) r, g i + g 0
        = g (-((r : ℤ) + 1)) + g ((r : ℤ) + 1) +
          ((∑ i ∈ Finset.Icc (-(r : ℤ)) r, g i) + g 0) := by rw [add_assoc _ _ (g 0)]
      _ = _ := by rw [ih]; abel

theorem card_Icc_neg (r : ℕ) : ((Finset.Icc (-(r : ℤ)) r).card : ℝ) = 2 * r + 1 := by
  rw [Int.card_Icc, show ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 by omega]
  push_cast
  ring

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem zpow_natCast_apply (T : α ≃ᵐ α) (k : ℕ) (x : α) :
    (T.toEquiv ^ (k : ℤ)) x = T^[k] x := by
  rw [zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv]

theorem zpow_neg_natCast_apply (T : α ≃ᵐ α) (k : ℕ) (x : α) :
    (T.toEquiv ^ (-(k : ℤ))) x = T.symm^[k] x := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.coe_inv,
    MeasurableEquiv.coe_toEquiv_symm]

/-- Integer powers of a measurable equivalence are measurable. -/
theorem measurable_zpow (T : α ≃ᵐ α) (i : ℤ) : Measurable ⇑(T.toEquiv ^ i) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · rw [show ⇑(T.toEquiv ^ (n : ℤ)) = T^[n] from funext (zpow_natCast_apply T n)]
    exact T.measurable.iterate n
  · rw [show ⇑(T.toEquiv ^ (-(n : ℤ))) = T.symm^[n] from funext (zpow_neg_natCast_apply T n)]
    exact T.symm.measurable.iterate n

/-- A measurable equivalence and its inverse have the same invariant sets. -/
theorem invariants_symm (T : α ≃ᵐ α) :
    MeasurableSpace.invariants T.symm = MeasurableSpace.invariants T := by
  ext s
  simp only [MeasurableSpace.measurableSet_invariants]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · conv_lhs => rw [← h]
    ext x
    simp
  · conv_lhs => rw [← h]
    ext x
    simp

/-- The symmetric sum of `f` along the orbit, through the one-sided Birkhoff sums. -/
theorem sum_Icc_zpow_eq (T : α ≃ᵐ α) (f : α → ℝ) (r : ℕ) (x : α) :
    ∑ i ∈ Finset.Icc (-(r : ℤ)) r, f ((T.toEquiv ^ i) x) =
      birkhoffSum T f (r + 1) x + birkhoffSum T.symm f (r + 1) x - f x := by
  have h := sum_Icc_neg_add (fun i : ℤ ↦ f ((T.toEquiv ^ i) x)) r
  simp only [zpow_natCast_apply, zpow_neg_natCast_apply, zpow_zero, Equiv.Perm.coe_one,
    id_eq] at h
  rw [birkhoffSum, birkhoffSum]
  linarith

/-- **Two-sided Birkhoff theorem.** -/
theorem ae_tendsto_sum_zpow_div_condExp [IsFiniteMeasure μ] {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {f : α → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℕ ↦ (∑ i ∈ Finset.Icc (-(r : ℤ)) r, f ((T.toEquiv ^ i) x)) /
      (2 * r + 1)) atTop (𝓝 (μ[f | MeasurableSpace.invariants T] x)) := by
  have hTs : MeasurePreserving T.symm μ μ := hT.symm T
  have hback := ae_tendsto_birkhoffAverage_condExp hTs hf
  rw [invariants_symm] at hback
  filter_upwards [ae_tendsto_birkhoffAverage_condExp hT hf, hback] with x h1 h2
  set L := μ[f | MeasurableSpace.invariants T] x
  have h1' := (tendsto_add_atTop_iff_nat 1).2 h1
  have h2' := (tendsto_add_atTop_iff_nat 1).2 h2
  have hu : Tendsto (fun r : ℕ ↦ (2 * (r : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hinv : Tendsto (fun r : ℕ ↦ (2 * (r : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hu
  have hlim : Tendsto (fun r : ℕ ↦ (1 + (2 * (r : ℝ) + 1)⁻¹) / 2 *
      (birkhoffAverage ℝ T f (r + 1) x + birkhoffAverage ℝ T.symm f (r + 1) x) -
        f x * (2 * (r : ℝ) + 1)⁻¹) atTop (𝓝 ((1 + 0) / 2 * (L + L) - f x * 0)) :=
    ((((tendsto_const_nhds.add hinv).div_const 2).mul (h1'.add h2')).sub
      (tendsto_const_nhds.mul hinv))
  rw [show (1 + 0) / 2 * (L + L) - f x * 0 = L by ring] at hlim
  refine hlim.congr fun r ↦ ?_
  have hr : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [sum_Icc_zpow_eq, birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul]
  push_cast at hr1 ⊢
  field_simp
  ring

/-- On a probability space, the conditional expectation on the invariant σ-algebra of an ergodic
map is almost everywhere the constant `∫ f`. -/
theorem condExp_invariants_ae_eq_integral [IsProbabilityMeasure μ] {T : α → α}
    (hT : Ergodic T μ) (f : α → ℝ) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ ↦ ∫ y, f y ∂μ := by
  obtain ⟨c, hc⟩ := hT.toPreErgodic.ae_eq_const_of_ae_eq_comp
    (measurable_condExp_invariants (μ := μ) f) (condExp_invariants_comp (μ := μ) f)
  have hc' : c = ∫ y, f y ∂μ := by
    rw [← integral_condExp (MeasurableSpace.invariants_le T), integral_congr_ae hc]
    simp
  rw [← hc']
  exact hc

/-- **Two-sided Birkhoff theorem, ergodic case.** -/
theorem ae_tendsto_sum_zpow_div_integral [IsProbabilityMeasure μ] {T : α ≃ᵐ α}
    (hT : Ergodic T μ) {f : α → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℕ ↦ (∑ i ∈ Finset.Icc (-(r : ℤ)) r, f ((T.toEquiv ^ i) x)) /
      (2 * r + 1)) atTop (𝓝 (∫ y, f y ∂μ)) := by
  filter_upwards [ae_tendsto_sum_zpow_div_condExp hT.toMeasurePreserving hf,
    condExp_invariants_ae_eq_integral hT f] with x hx hcx
  rwa [hcx] at hx

end AhlbergHoffman
