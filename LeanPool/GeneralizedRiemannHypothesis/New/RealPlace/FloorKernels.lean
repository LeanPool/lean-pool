/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.Probability.IdentDistrib
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.CuspKernel.CircleMean
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.FlatCharts

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Laws of floor kernels; pairing on one floor is integral of next floor's pairings. -/

@[expose] public section

namespace GRH

namespace Level

open MeasureTheory Measure ProbabilityTheory Set
attribute [-simp] Subtype.forall
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)

lemma exists_ne_zero_of_pivotModulus (h : F.pivotModulus l k g y ≠ 0) : ∃ x ∈ GT l,
  k (x * g) (x * y) ≠ 0 := by
  obtain ⟨σ, hσ, h⟩ := exists_ne_zero_of_ae ae_floorMeasure_mem h
  obtain ⟨τ, hτ, h⟩ := exists_ne_zero_of_ae (ae_descConv_mem ae_floorMeasure_mem)
    (ne_bot_of_le_ne_bot h (eNorm_integral_le_lintegral_eNorm _))
  exact ⟨τ * σ, mul_mem (floorGroup_anti l.le_succ hτ) hσ, fun e ↦ h (by simp [← mul_assoc, e])⟩

lemma lintegral_upperPairing_sq_le (hl : l ≤ 𝔰.ϱ) : ∫⁻ σ, ‖F.upperPairing (l + 1) k (σ * g)
  (σ * (g * x))‖ₑ ^ 2 ∂F.floorMeasure l ≤ F.weightedSquareSum k x l g
  / F.floorWeight l g x := by rw [weightedSquareSum]; simp_all [← lintegral_const_mul',
  ENNReal.le_div_iff_mul_le, mul_comm, lintegral_mono_fn', weightedSquare]

namespace IsPairingKernel

include hk

@[fun_prop] lemma stronglyMeasurable_upperPairing : StronglyMeasurable ↿(F.upperPairing l k) :=
  .integral_prod_right (hk.rec (by fun_prop))

lemma mono (h : j ≤ l) : F.IsPairingKernel l k d :=
  {hk with conj_eq_self := (hk.conj_eq_self · <| floorGroup_anti h ·)}

lemma integrable_upperMeasure l g y : Integrable (fun x ↦ k (x * g) (x * y)) (F.upperMeasure l) :=
  (hk.exists_lintegral_le l).elim fun _ ⟨a, b⟩ ↦
  ⟨⟨_, hk.rec (by fun_prop), .rfl⟩, (b ..).trans_lt a⟩

lemma upperPairing_eq_integral_succ :
  Integrable (fun σ ↦ F.upperPairing (l + 1) k (σ * g) (σ * y)) (F.floorMeasure l) ∧
  F.upperPairing l k g y = ∫ σ, F.upperPairing (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by
  have I := hk.integrable_upperMeasure l g y
  have convolution : F.upperMeasure l = _ := upperMeasure_eq_succ_mconv
  rw [convolution] at I
  simp only [upperPairing, convolution, ← mul_assoc]
  have J := I.comp_measurable measurable_mul
  use J.integral_prod_right, integral_mconv I ▸ integral_integral_swap J

lemma enorm_upperPairing_le : ‖F.upperPairing l k g y‖ₑ ≤ F.pivotModulus l k g y :=
  hk.upperPairing_eq_integral_succ.2 ▸ eNorm_integral_le_lintegral_eNorm _

lemma upperPairing_invariant (hl : j ≤ l) (hs : s ∈ unitriGroup l ⊓ GT j) :
  F.upperPairing l k (s * g) (s * y) = F.upperPairing l k g y := by
  induction e : 𝔰.ϱ + 2 - l generalizing l s g y with
  | zero =>
    have := @hk.law 𝔰.n s s
    simp_all [upperPairing, descConv, unipotentBelow_eq_besselU, hk.conj_eq_self,
      unitriGroup_top_eq_besselU.le (unitriGroup_anti (by lia) hs.1)]
  | succ _ ih =>
    repeat rw [hk.upperPairing_eq_integral_succ.2]
    apply IdentDistrib.integral_eq ⟨_, _, ext_of_lintegral _ fun _ _ ↦ by
      rw [lintegral_map, eq_comm, lintegral_map, ← lintegral_floorMeasure_mul_right
        (floorGroup_anti hl) _ hs]
      all_goals try fun_prop
      · simp only [mul_assoc]
      · exact fun γ hγ x ↦ congrArg _ (by
          simpa only [mul_assoc] using ih (hl.trans l.le_succ) hγ (by lia))⟩ <;> fun_prop

@[fun_prop] lemma measurable_weightedSquareSum : Measurable ↿(F.weightedSquareSum k · l ·) := by
  fun_induction F.weightedSquareSum k 1 l 1 <;> unfold weightedSquareSum <;>
    simp_all only [Order.lt_add_one_iff, forall_const, ↓reduceIte, not_le, ite_eq_right] <;>
    fun_prop

lemma weightedSquare_invariant_support : (unitriGroup (j + 1)).FixesLeft (F.weightedSquare j k x) ∧
  ∀ g, ¬F.IsNear (j + 1) g → F.weightedSquare j k x g = 0 :=
  ⟨fun s h ↦ (exists_floorGroup_mul_unipotentBelow (unitriGroup_anti le_self_add h)).elim fun _ ⟨_,
  _, b, _⟩ ↦ by simp_all [weightedSquare,
  hk.upperPairing_invariant, mul_mem_cancel_right, unipotentBelow_le_unitriGroup b, hk.law,
  ← ofReal_norm], by simp; grind [isNear_of_upperPairing_ne_zero]⟩

lemma weightedSquareSum_invariant_support x : (unitriGroup j).FixesLeft
  (F.weightedSquareSum k x j) ∧ ∀ g, ¬F.IsNear j g → F.weightedSquareSum k x j g = 0 := by
  fun_induction F.weightedSquareSum k x j 1 <;> simp only [Subgroup.FixesLeft] <;>
    unfold weightedSquareSum <;>
    simp_all only [Order.lt_add_one_iff, Subgroup.FixesLeft, forall_const, ↓reduceIte,
      not_le, ite_eq_right, implies_true, and_self]
  use fun s h g ↦ .trans (by simp) (lintegral_floorMeasure_mul_right le_top
    (by simp_all [hk.weightedSquare_invariant_support, hk.mono]) ⟨h, ⟨⟩⟩)
  rename_i ih
  intro g far
  by_contra nonzero
  obtain ⟨σ, hσ, h⟩ := exists_ne_zero_of_ae F.ae_floorMeasure_mem nonzero
  have far' : ¬F.IsNear (_ + 1) (σ * g) := fun near ↦
    far (IsNear.of_floorGroup_mul near hσ (Nat.le_succ _))
  exact h (by rw [hk.weightedSquare_invariant_support.2 _ far',
    (ih (hk.mono (Nat.le_succ _))).2 _ far', add_zero])

/-- Cauchy–Schwarz on floor l, for a kernel k (`Level.IsPairingKernel`). If |k_{l+1}(σg, σy)|² ≤
u(σg)v(σ) on H_l, with u, v measurable and u of mass ≤ K on near points (`Level.FloorMassLe`),
then (∫|k_{l+1}(σg, σy)| dθ_l)² ≤ K ∫ v dθ_l. -/
lemma pivotModulus_sq_le {u v} (hK : F.FloorMassLe l K u) (h :
  ∀ σ ∈ GT l, ‖F.upperPairing (l + 1) k (σ * g) (σ * y)‖ₑ ^ 2 ≤ u (σ
  * g) * v σ := by exact fun _ _ ↦ (one_mul _).ge) (hu : Measurable u := by fun_prop) (hv :
  Measurable v := by fun_prop) : F.pivotModulus l k g y ^ 2 ≤ K * ∫⁻ σ, v σ ∂F.floorMeasure l := by
  nth_grw 1 [pivotModulus, ← lintegral_floorMeasure_congr rfl eqOn_indicator,
    ← setLIntegral_eq_of_support_subset, sq_lintegral_le, hK g, restrict_le_self]
  all_goals first
    | fun_prop
    | exact fun σ hσ ↦ hk.isNear_of_upperPairing_ne_zero (y := σ * y) fun e ↦
        hσ (by simp [indicator, e])
    | exact fun σ ↦ by by_cases hσ : σ ∈ GT l <;> simp [indicator, hσ, h σ]

lemma selfNorm_eq_add_succ (hl : l ≤ 𝔰.ϱ) : F.selfNorm l k x = ∫⁻ g, F.weightedSquare l k x
  g ∂descConv F.floorMeasure 0 (l + 1) + F.selfNorm (l + 1) k x := by erw [← lintegral_add_left,
  descConv_succ, lintegral_mconv_symm] <;> first | fun_prop | grind [weightedSquareSum, selfNorm]

lemma selfNorm_le_selfNorm_zero (hl : l ≤ 𝔰.n) : F.selfNorm l k x ≤ F.selfNorm 0 k x := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => grind [selfNorm_eq_add_succ (l := l), le_add_self]

end IsPairingKernel

end Level

end GRH
