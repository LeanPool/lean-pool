/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Soundness.Regularized
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Basify
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Transforms

(section `Core2` of the figure-eight soundness proof)
-/

@[expose] public section

open ComplexConjugate


open ComplexConjugate Set Filter Topology

namespace Figure8

lemma accel_perm (σ : Equiv.Perm (Fin 3)) (q : Fin 3 → ℂ) (i : Fin 3) :
    accel (fun k => q (σ k)) i = accel q (σ i) := by
  rw [accel_eq_sum, accel_eq_sum]
  exact Equiv.sum_comp σ (fun j => (q j - q (σ i)) / ((‖q j - q (σ i)‖ ^ 3 : ℝ) : ℂ))

lemma accel_neg (q : Fin 3 → ℂ) (i : Fin 3) : accel (fun k => -q k) i = -accel q i := by
  rw [accel_eq_sum, accel_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show -q j - -q i = -(q j - q i) by ring, norm_neg, neg_div]

lemma accel_conj (q : Fin 3 → ℂ) (i : Fin 3) :
    accel (fun k => conj (q k)) i = conj (accel q i) := by
  rw [accel_eq_sum, accel_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sub, Complex.norm_conj, map_div₀, Complex.conj_ofReal]

/-! ### transforms of solutions -/

lemma isSolAt_perm (σ : Equiv.Perm (Fin 3)) {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y t) :
    IsSolAt (fun s k => y s (σ k)) t := by
  refine ⟨fun i j hij => h.1 _ _ (σ.injective.ne hij), fun i => h.2.1 (σ i), fun i => ?_⟩
  rw [h.2.2 (σ i), accel_perm]

lemma isSolAt_neg {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y t) :
    IsSolAt (fun s k => -y s k) t := by
  refine ⟨fun i j hij e => h.1 i j hij (neg_inj.mp e), fun i => (h.2.1 i).neg, fun i => ?_⟩
  have e1 : (fun s => -y s i) = -(fun s => y s i) := rfl
  rw [e1, deriv.neg', show (fun x => -deriv (fun s => y s i) x) = -(deriv fun s => y s i) from rfl,
    deriv.neg, h.2.2 i, accel_neg]

lemma isSolAt_conj {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y t) :
    IsSolAt (fun s k => conj (y s k)) t := by
  refine ⟨fun i j hij e => h.1 i j hij ((starRingEnd ℂ).injective e), fun i => ?_, fun i => ?_⟩
  · have hc : ContDiff ℝ 2 (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
    exact hc.contDiffAt.comp t (h.2.1 i)
  · have e1 := deriv.star' (𝕜 := ℝ) (f := fun s => y s i)
    have e2 := deriv.star' (𝕜 := ℝ) (f := deriv fun s => y s i)
    simp only [Complex.star_def] at e1 e2
    rw [e1, e2]
    change conj (deriv (deriv fun s => y s i) t) = _
    rw [h.2.2 i, accel_conj]

lemma isSolAt_shift (c : ℝ) {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y (t + c)) :
    IsSolAt (fun s => y (s + c)) t := by
  refine ⟨h.1, fun i => ?_, fun i => ?_⟩
  · exact (h.2.1 i).comp t ((contDiffAt_id).add contDiffAt_const)
  · have e1 : deriv (fun s => y (s + c) i) = fun s => deriv (fun s => y s i) (s + c) := by
      funext s; exact deriv_comp_add_const (f := fun s => y s i) ..
    rw [e1, deriv_comp_add_const (f := deriv fun s => y s i), h.2.2 i]

lemma isSolAt_reflect (c : ℝ) {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y (c - t)) :
    IsSolAt (fun s => y (c - s)) t := by
  refine ⟨h.1, fun i => ?_, fun i => ?_⟩
  · exact (h.2.1 i).comp t (contDiffAt_const.sub contDiffAt_id)
  · have e1 : deriv (fun s => y (c - s) i) = fun s => -deriv (fun s => y s i) (c - s) := by
      funext s; exact deriv_comp_const_sub (f := fun s => y s i) ..
    rw [e1, show (fun s => -deriv (fun s => y s i) (c - s))
        = -(fun s => deriv (fun s => y s i) (c - s)) from rfl, deriv.neg,
      deriv_comp_const_sub (f := deriv fun s => y s i), neg_neg, h.2.2 i]

/-! ### lifts of transforms -/

lemma lift_perm (σ : Equiv.Perm (Fin 3)) (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (fun s k => y s (σ k)) t = (fun k => (lift y t).1 (σ k), fun k => (lift y t).2 (σ k)) :=
  rfl

lemma lift_neg (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (fun s k => -y s k) t = (fun k => -(lift y t).1 k, fun k => -(lift y t).2 k) := by
  simp only [lift, Prod.mk.injEq, true_and]
  funext k
  exact deriv.neg

lemma lift_conj (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (fun s k => conj (y s k)) t = (fun k => conj ((lift y t).1 k),
        fun k => conj ((lift y t).2 k)) := by
  simp only [lift, Prod.mk.injEq, true_and]
  funext k
  exact deriv.star (𝕜 := ℝ) (f := fun s => y s k)

lemma lift_shift (c : ℝ) (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (fun s => y (s + c)) t = lift y (t + c) := by
  simp only [lift, Prod.mk.injEq, true_and]
  funext k
  exact deriv_comp_add_const (f := fun s => y s k) ..

lemma lift_reflect (c : ℝ) (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (fun s => y (c - s)) t = ((lift y (c - t)).1, fun k => -(lift y (c - t)).2 k) := by
  simp only [lift, Prod.mk.injEq, true_and]
  funext k
  exact deriv_comp_const_sub (f := fun s => y s k) ..

end Figure8
