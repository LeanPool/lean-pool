/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Symmetry.Arc
import LeanPool.FigureEight.Symmetry.Transforms
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Extension

(section `Core5` of the figure-eight soundness proof)
-/

@[expose] public section

open ComplexConjugate


open ComplexConjugate Set Filter Topology

namespace Figure8

variable {τ ε : ℝ} {y : ℝ → Fin 3 → ℂ}

lemma floor_bounds (hτ : 0 < τ) (t : ℝ) :
    2 * τ * ⌊t / (2 * τ)⌋ ≤ t ∧ t < 2 * τ * (⌊t / (2 * τ)⌋ + 1) := by
  have h2 : 0 < 2 * τ := by positivity
  have a := Int.floor_le (t / (2 * τ))
  have b := Int.lt_floor_add_one (t / (2 * τ))
  constructor
  · have := mul_le_mul_of_nonneg_left a h2.le
    rwa [mul_div_cancel₀ _ h2.ne'] at this
  · have := mul_lt_mul_of_pos_left b h2
    rwa [mul_div_cancel₀ _ h2.ne'] at this

lemma floor_eq_of (hτ : 0 < τ) {t : ℝ} {n : ℤ} (h1 : 2 * τ * n ≤ t) (h2 : t < 2 * τ * (n + 1)) :
    ⌊t / (2 * τ)⌋ = n := by
  have h2τ : 0 < 2 * τ := by positivity
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ h2τ]; linarith
  · rw [div_lt_iff₀ h2τ]; linarith

lemma Shn_zero (τ : ℝ) (W : ℝ → Fin 3 → ℂ) : Shn τ 0 W = W := by
  funext t k; simp [Shn, sg]

lemma Q_eventually (h : ArcData τ ε y) (t : ℝ) :
    Qf τ y =ᶠ[𝓝 t] Shn τ ⌊t / (2 * τ)⌋ (Zf τ y) := by
  have hτ := h.tau_pos; have hε := h.eps_pos
  set n := ⌊t / (2 * τ)⌋ with hn
  obtain ⟨b1, b2⟩ := floor_bounds hτ t
  rcases b1.lt_or_eq with hlt | heq
  · filter_upwards [Ioo_mem_nhds hlt b2] with s hs
    simp only [Qf]
    rw [floor_eq_of hτ hs.1.le hs.2]
  · set δ := min ε (2 * τ)
    have hδ : 0 < δ := lt_min hε (by positivity)
    have hlo : t - δ < t := by linarith
    filter_upwards [Ioo_mem_nhds hlo b2] with s hs
    simp only [Qf]
    by_cases hst : t ≤ s
    · rw [floor_eq_of hτ (n := n) (heq.le.trans hst) hs.2]
    · push Not at hst
      have hfl : ⌊s / (2 * τ)⌋ = n - 1 := by
        apply floor_eq_of hτ
        · push_cast
          have : δ ≤ 2 * τ := min_le_right _ _
          nlinarith [hs.1]
        · push_cast; linarith
      rw [hfl]
      -- Shn (n-1) Z s = Shn (n-1) (Shn 1 Z) s = Shn n Z s
      have e2 : Shn τ n (Zf τ y) = Shn τ (n - 1) (Shn τ 1 (Zf τ y)) := by
        rw [Shn_one_Shn]; simp
      rw [e2]
      funext k
      simp only [Shn]
      congr 1
      have hu : s - 2 * τ * ((n - 1 : ℤ) : ℝ) ∈ Ioo (2 * τ - ε) (2 * τ + ε) := by
        push_cast
        have : δ ≤ ε := min_le_left _ _
        constructor <;> nlinarith [hs.1]
      exact congrFun (congrArg Prod.fst (Zf_eq_Sh h _ hu)) _

lemma Q_sol (h : ArcData τ ε y) (t : ℝ) : IsSolAt (Qf τ y) t := by
  have hτ := h.tau_pos; have hε := h.eps_pos
  obtain ⟨b1, b2⟩ := floor_bounds hτ t
  refine isSolAt_congr (Q_eventually h t).symm (isSolAt_Shn τ _ (Zf_sol h _ ⟨?_, ?_⟩)) <;>
    nlinarith

lemma Q_add (h : ArcData τ ε y) (t : ℝ) (k : Fin 3) :
    Qf τ y (t + 2 * τ) k = -conj (Qf τ y t (rot.symm k)) := by
  have hτ := h.tau_pos
  have hfl : ⌊(t + 2 * τ) / (2 * τ)⌋ = ⌊t / (2 * τ)⌋ + 1 := by
    rw [show (t + 2 * τ) / (2 * τ) = t / (2 * τ) + 1 by field_simp, Int.floor_add_one]
  simp only [Qf, Shn, hfl, sg_succ]
  have e1 : t + 2 * τ - 2 * τ * ((⌊t / (2 * τ)⌋ + 1 : ℤ) : ℝ) = t - 2 * τ * (⌊t / (2 * τ)⌋ : ℝ) :=
      by
    push_cast; ring
  have e2 : (rot ^ (-(⌊t / (2 * τ)⌋ + 1))) k = (rot ^ (-⌊t / (2 * τ)⌋)) (rot.symm k) := by
    rw [show rot.symm k = (rot ^ (-1 : ℤ)) k by simp, ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2; ring
  rw [e1, e2]

lemma Q_add_fun (h : ArcData τ ε y) :
    (fun t => Qf τ y (t + 2 * τ)) = fun t k => -conj ((fun t k => Qf τ y t (rot.symm k)) t k) := by
  funext t k; exact Q_add h t k

/-- The lift transform for a time shift by `2τ`. -/
noncomputable def TA (P : PS) : PS :=
  (fun k => -conj (P.1 (rot.symm k)), fun k => -conj (P.2 (rot.symm k)))

lemma lift_Q_add (h : ArcData τ ε y) (t : ℝ) :
    lift (Qf τ y) (t + 2 * τ) = TA (lift (Qf τ y) t) := by
  unfold TA
  rw [← lift_shift, Q_add_fun h, lift_neg (fun t k => conj ((fun t k => Qf τ y t (rot.symm k)) t
      k)),
    lift_conj, lift_perm]

lemma lift_Q_Z (h : ArcData τ ε y) : ∀ t ∈ Icc 0 (2 * τ), lift (Qf τ y) t = lift (Zf τ y) t := by
  intro t ht
  have hτ := h.tau_pos
  rw [lift_congr (Q_eventually h t)]
  rcases ht.2.lt_or_eq with hlt | heq
  · rw [floor_eq_of hτ (n := 0) (by simpa using ht.1) (by simpa using hlt), Shn_zero]
  · have hε := h.eps_pos
    rw [floor_eq_of hτ (n := 1) (by simp [heq]) (by rw [heq]; push_cast; linarith)]
    exact (Zf_eq_Sh h t ⟨by linarith, by linarith⟩).symm

lemma sol_unique_global {y z : ℝ → Fin 3 → ℂ} (hy : ∀ t, IsSolAt y t) (hz : ∀ t, IsSolAt z t)
    {t₀ : ℝ} (h0 : lift y t₀ = lift z t₀) (t : ℝ) : lift y t = lift z t := by
  have := sol_unique (a := -(|t| + |t₀| + 1)) (b := |t| + |t₀| + 1) (fun s _ => hy s) (fun s _ => hz
      s)
    (t₀ := t₀) ⟨by linarith [neg_abs_le t₀, abs_nonneg t],
        by linarith [le_abs_self t₀, abs_nonneg t]⟩ h0
  exact this t ⟨by linarith [neg_abs_le t, abs_nonneg t₀],
      by linarith [le_abs_self t, abs_nonneg t₀]⟩

lemma Q_odd (h : ArcData τ ε y) (t : ℝ) : Qf τ y (-t) 0 = -Qf τ y t 0 := by
  have hτ := h.tau_pos; have hε := h.eps_pos
  set W : ℝ → Fin 3 → ℂ := fun s k => -((fun s k => (fun s => Qf τ y (0 - s)) s (sw12 k)) s k)
  have hW : ∀ s, IsSolAt W s := fun s =>
    isSolAt_neg (isSolAt_perm sw12 (isSolAt_reflect 0 (Q_sol h _)))
  have h0 : lift W 0 = lift (Qf τ y) 0 := by
    simp only [W]
    rw [lift_neg (fun s k => (fun s => Qf τ y (0 - s)) s (sw12 k)), lift_perm, lift_reflect]
    simp only [sub_zero]
    have hz : lift (Qf τ y) 0 = lift y 0 := by
      rw [lift_Q_Z h 0 ⟨le_rfl, by linarith⟩, lift_Zf_zero h]
    rw [hz]
    simp only [lift, Prod.mk.injEq]
    constructor
    · funext k; fin_cases k
      · simp [h.i0]
      · simp [h.i1]
      · simp [h.i1]
    · funext k; fin_cases k
      · simp
      · simp [h.i2]
      · simp [h.i2]
  have := congrArg Prod.fst (sol_unique_global hW (Q_sol h) h0 t)
  have := congrFun this 0
  simp only [W, lift, zero_sub, sw12_0] at this
  linear_combination -this

end Figure8
