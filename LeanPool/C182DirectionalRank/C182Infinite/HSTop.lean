/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Infinite.HSEnergy
import Mathlib.Tactic.NoncommRing

/-! # HS Top -/

@[expose] public section
noncomputable section

open Filter Function ContinuousLinearMap
open scoped Topology ENNReal NNReal InnerProductSpace InnerProduct

namespace C182Infinite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I : Type*}

/-- Continuous complex-linear endomorphisms of an inner product space. -/
abbrev End (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

variable (e : HilbertBasis I ℂ H)

/-- Convergence with the Hilbert–Schmidt energy of the error tending to zero in the given basis. -/
def HSConverges (T : ℕ → End H) (A : End H) : Prop :=
  Tendsto (fun n => hsEnergy e (T n - A)) atTop (𝓝 0)

omit [CompleteSpace H] in
theorem hsEnergy_finite_sum (s : Finset ι) (f : ι → End H)
    (hf : ∀ i ∈ s, hsEnergy e (f i) ≠ ⊤) : hsEnergy e (∑ i ∈ s, f i) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsEnergy]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ne_top_of_le_ne_top ?_ (hsEnergy_add_le e _ _)
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num)
      (hf i (Finset.mem_insert_self _ _)), ENNReal.mul_ne_top (by norm_num)
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))⟩

theorem HSConverges.opNorm {T : ℕ → End H} {A : End H} (h : HSConverges e T A) :
    Tendsto T atTop (𝓝 A) := by
  have hz : Tendsto (fun n => ENNReal.ofReal (‖T n - A‖^2)) atTop (𝓝 0) := by
    exact (tendsto_const_nhds (x := (0 : ℝ≥0∞))).squeeze h
      (fun _ => zero_le) (fun n => opNorm_sq_le_hsEnergy e e _)
  have hr := (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp hz
  have hs : Tendsto (fun n => ‖T n - A‖^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,ENNReal.toReal_ofReal (sq_nonneg _)] using hr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using ht

omit [CompleteSpace H] in
theorem HSConverges.add {T U : ℕ → End H} {A B : End H}
    (hT : HSConverges e T A) (hU : HSConverges e U B) :
    HSConverges e (fun n => T n + U n) (A+B) := by
  have bound (n : ℕ) : hsEnergy e (T n + U n - (A+B)) ≤
      2*hsEnergy e (T n-A) + 2*hsEnergy e (U n-B) := by
    rw [show T n+U n-(A+B) = (T n-A)+(U n-B) by abel]
    exact hsEnergy_add_le e _ _
  have h₁ := ENNReal.Tendsto.const_mul (a := 2) hT (by norm_num)
  have h₂ := ENNReal.Tendsto.const_mul (a := 2) hU (by norm_num)
  have hr : Tendsto (fun n => 2*hsEnergy e (T n-A)+2*hsEnergy e (U n-B)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using h₁.add h₂
  exact (tendsto_const_nhds (x := (0:ℝ≥0∞))).squeeze hr (fun _ => zero_le) bound

omit [CompleteSpace H] in
theorem HSConverges.neg {T : ℕ → End H} {A : End H} (hT : HSConverges e T A) :
    HSConverges e (fun n => -T n) (-A) := by
  unfold HSConverges
  have eqn (n : ℕ) : -T n - (-A) = -(T n-A) := by abel
  simp_rw [eqn,hsEnergy_neg]
  exact hT

omit [CompleteSpace H] in
theorem HSConverges.sub {T U : ℕ → End H} {A B : End H}
    (hT : HSConverges e T A) (hU : HSConverges e U B) :
    HSConverges e (fun n => T n - U n) (A-B) := by
  simpa only [sub_eq_add_neg] using hT.add e (hU.neg e)

omit [CompleteSpace H] in
theorem HSConverges.zero : HSConverges e (fun _ => 0) 0 := by
  simp [HSConverges,hsEnergy]

omit [CompleteSpace H] in
theorem HSConverges.sum {ι : Type*} (s : Finset ι) (T : ι → ℕ → End H) (A : ι → End H)
    (h : ∀ i ∈ s, HSConverges e (T i) (A i)) :
    HSConverges e (fun n => ∑ i ∈ s, T i n) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using HSConverges.zero e
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add e
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [CompleteSpace H] in
private theorem coeff_tendsto {A : ℕ → End H} {B : End H} (h : Tendsto A atTop (𝓝 B)) :
    Tendsto (fun n => ENNReal.ofReal (‖A n‖ ^ 2)) atTop (𝓝 (ENNReal.ofReal (‖B‖^2))) :=
  ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h.norm.pow 2)

omit [CompleteSpace H] in
/-- Operator-norm varying left factor times a Hilbert–Schmidt varying factor. -/
theorem HSConverges.mul_left {T L : ℕ → End H} {A B : End H}
    (hT : HSConverges e T A) (hL : Tendsto L atTop (𝓝 B)) (ha : hsEnergy e A ≠ ⊤) :
    HSConverges e (fun n => L n * T n) (B*A) := by
  let r (n : ℕ) := ENNReal.ofReal (‖L n‖^2) * hsEnergy e (T n-A)
  let s (n : ℕ) := ENNReal.ofReal (‖L n-B‖^2) * hsEnergy e A
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.mul (coeff_tendsto hL) (Or.inr (by simp))
      hT (Or.inr ENNReal.ofReal_ne_top)
  have hdiff : Tendsto (fun n => L n-B) atTop (𝓝 0) := by
    simpa only [sub_self] using hL.sub (tendsto_const_nhds (x := B))
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),ENNReal.ofReal_zero,zero_mul] using
      ENNReal.Tendsto.mul_const (b := hsEnergy e A) (coeff_tendsto hdiff) (Or.inr ha)
  have hup (n : ℕ) : hsEnergy e (L n * T n - B*A) ≤ 2*r n+2*s n := by
    rw [show L n * T n - B*A = L n * (T n-A) + (L n-B)*A by noncomm_ring]
    exact (hsEnergy_add_le e _ _).trans
      (add_le_add (mul_le_mul' le_rfl (hsEnergy_comp_left e _ _))
        (mul_le_mul' le_rfl (hsEnergy_comp_left e _ _)))
  have hbound := (ENNReal.Tendsto.const_mul (a := 2) hr (by norm_num)).add
    (ENNReal.Tendsto.const_mul (a := 2) hs (by norm_num))
  have hz : Tendsto (fun n => 2*r n+2*s n) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using hbound
  exact (tendsto_const_nhds (x := (0 : ℝ≥0∞))).squeeze hz (fun _ => zero_le) hup

theorem HSConverges.adjoint {T : ℕ → End H} {A : End H} (hT : HSConverges e T A) :
    HSConverges e (fun n => (T n).adjoint) A.adjoint := by
  unfold HSConverges
  simp_rw [← map_sub (ContinuousLinearMap.adjoint : End H ≃ₗᵢ⋆[ℂ] End H),
    hsEnergy_adjoint e e]
  exact hT

/-- Right multiplication uses the previously derived exact adjoint identity. -/
theorem HSConverges.mul_right {T L : ℕ → End H} {A B : End H}
    (hT : HSConverges e T A) (hL : Tendsto L atTop (𝓝 B)) (ha : hsEnergy e A ≠ ⊤) :
    HSConverges e (fun n => T n * L n) (A*B) := by
  have hl : Tendsto (fun n => (L n).adjoint) atTop (𝓝 B.adjoint) :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp hL
  have ht := (hT.adjoint e).mul_left e hl (by rwa [hsEnergy_adjoint e e])
  have hat := ht.adjoint e
  have hEq (X Y : End H) : (X.adjoint * Y.adjoint).adjoint = Y * X := by
    change star (star X * star Y) = Y * X
    rw [star_mul,star_star,star_star]
  simpa only [hEq] using hat

end C182Infinite
