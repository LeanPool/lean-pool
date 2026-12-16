/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Soundness.Regularized
import LeanPool.FigureEight.Symmetry.Transforms
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Congruence

(section `Core3` of the figure-eight soundness proof)
-/

@[expose] public section

open ComplexConjugate


open ComplexConjugate Set Filter Topology

namespace Figure8

lemma isSolAt_congr {y z : ℝ → Fin 3 → ℂ} {t : ℝ} (h : y =ᶠ[𝓝 t] z) (hy : IsSolAt y t) :
    IsSolAt z t := by
  have hc : ∀ i, (fun s => y s i) =ᶠ[𝓝 t] (fun s => z s i) :=
      fun i => h.mono fun s hs => congrFun hs i
  have ht : y t = z t := h.eq_of_nhds
  refine ⟨fun i j hij => by rw [← ht]; exact hy.1 i j hij,
    fun i => (hy.2.1 i).congr_of_eventuallyEq (hc i).symm, fun i => ?_⟩
  have hd : (deriv fun s => y s i) =ᶠ[𝓝 t] (deriv fun s => z s i) := (hc i).deriv
  rw [← hd.deriv_eq, ← ht, hy.2.2 i]

lemma lift_congr {y z : ℝ → Fin 3 → ℂ} {t : ℝ} (h : y =ᶠ[𝓝 t] z) : lift y t = lift z t := by
  have hc : ∀ i, (fun s => y s i) =ᶠ[𝓝 t] (fun s => z s i) :=
      fun i => h.mono fun s hs => congrFun hs i
  simp only [lift, h.eq_of_nhds, Prod.mk.injEq, true_and]
  funext i; exact (hc i).deriv_eq

/-- an equality of solutions on an open set gives eventual equality -/
lemma eventuallyEq_of_lift {y z : ℝ → Fin 3 → ℂ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (h : ∀ s ∈ Ioo a b, lift y s = lift z s) : y =ᶠ[𝓝 t] z := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact congrArg Prod.fst (h s hs)

/-! ### the symmetry operations -/

/-- `k ↦ k + 1` -/
def rot : Equiv.Perm (Fin 3) := finRotate 3
/-- `k ↦ 1 - k` -/
def sw01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
/-- `k ↦ -k` -/
def sw12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

lemma rot_pow_three : rot ^ (3 : ℤ) = 1 := by
  ext k; fin_cases k <;> rfl

/-- `z ↦ (-conj)^n z` -/
noncomputable def sg (n : ℤ) (z : ℂ) : ℂ := if Even n then z else -conj z

lemma sg_succ (n : ℤ) (z : ℂ) : sg (n + 1) z = -conj (sg n z) := by
  unfold sg
  by_cases h : Even n
  · have : ¬ Even (n + 1) := by rw [Int.even_add_one]; exact not_not.mpr h
    simp [h, this]
  · have : Even (n + 1) := by rw [Int.even_add_one]; exact h
    simp [h, this]

/-- the `n`-th power of the shift `q_k(t + 2τ) = -conj q_{k-1}(t)` -/
noncomputable def Shn (τ : ℝ) (n : ℤ) (W : ℝ → Fin 3 → ℂ) : ℝ → Fin 3 → ℂ :=
  fun t k => sg n (W (t - 2 * τ * n) ((rot ^ (-n)) k))

lemma isSolAt_sg (n : ℤ) {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y t) :
    IsSolAt (fun s k => sg n (y s k)) t := by
  unfold sg
  by_cases hn : Even n
  · simpa [hn] using h
  · simpa [hn] using isSolAt_neg (isSolAt_conj h)

lemma isSolAt_Shn (τ : ℝ) (n : ℤ) {W : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt W (t - 2 * τ * n)) :
    IsSolAt (Shn τ n W) t := by
  have h1 : IsSolAt (fun s => W (s + -(2 * τ * n))) t :=
      isSolAt_shift _ (by simpa [sub_eq_add_neg] using h)
  have h2 := isSolAt_sg n (isSolAt_perm (rot ^ (-n)) h1)
  have e : Shn τ n W = fun s k => sg n (W (s + -(2 * τ * n)) ((rot ^ (-n)) k)) := by
    funext s k; simp only [Shn, sub_eq_add_neg]
  rw [e]; exact h2

lemma lift_sg (n : ℤ) (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (fun s k => sg n (y s k)) t = (fun k => sg n ((lift y t).1 k),
        fun k => sg n ((lift y t).2 k)) := by
  unfold sg
  by_cases hn : Even n
  · simp [hn]
  · simp only [hn, ite_false]
    rw [lift_neg (fun s k => conj (y s k)), lift_conj]

lemma lift_Shn (τ : ℝ) (n : ℤ) (W : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (Shn τ n W) t = (fun k => sg n ((lift W (t - 2 * τ * n)).1 ((rot ^ (-n)) k)),
      fun k => sg n ((lift W (t - 2 * τ * n)).2 ((rot ^ (-n)) k))) := by
  have e : Shn τ n W = fun s k => sg n ((fun s k => (fun s => W (s + -(2 * τ * n))) s ((rot ^ (-n))
      k)) s k) := by
    funext s k; simp [Shn, sub_eq_add_neg]
  rw [e, lift_sg, lift_perm, lift_shift]
  simp [sub_eq_add_neg]

lemma sg_negconj (n : ℤ) (z : ℂ) : sg n (-conj z) = -conj (sg n z) := by
  unfold sg; split_ifs <;> simp

lemma Shn_one_Shn (τ : ℝ) (m : ℤ) (W : ℝ → Fin 3 → ℂ) :
    Shn τ m (Shn τ 1 W) = Shn τ (m + 1) W := by
  funext t k
  simp only [Shn]
  rw [sg_succ]
  have hr : (rot ^ (-1 : ℤ)) ((rot ^ (-m)) k) = (rot ^ (-(m + 1))) k := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; ring
  have ht : t - 2 * τ * m - 2 * τ * ((1 : ℤ) : ℝ) = t - 2 * τ * ((m + 1 : ℤ) : ℝ) := by
    push_cast; ring
  have h1 : ∀ z : ℂ, sg 1 z = -conj z := fun z => by simp [sg]
  rw [h1, hr, ht, sg_negconj]

end Figure8
