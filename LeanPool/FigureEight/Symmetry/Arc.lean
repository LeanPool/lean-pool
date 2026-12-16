/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Symmetry.Congruence
import LeanPool.FigureEight.Symmetry.Transforms
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Arc

(section `Core4` of the figure-eight soundness proof)
-/

@[expose] public section

open ComplexConjugate


open ComplexConjugate Set Filter Topology

namespace Figure8

/-- the data of the fundamental arc `[0, τ] = [0, T/12]` -/
structure ArcData (τ ε : ℝ) (y : ℝ → Fin 3 → ℂ) : Prop where
  tau_pos : 0 < τ
  eps_pos : 0 < ε
  sol : ∀ t ∈ Ioo (-ε) (τ + ε), IsSolAt y t
  i0 : y 0 0 = 0
  i1 : y 0 2 = -y 0 1
  i2 : deriv (fun s => y s 1) 0 = deriv (fun s => y s 2) 0
  f0 : y τ 0 = conj (y τ 1)
  f1 : y τ 2 = conj (y τ 2)
  f2 : deriv (fun s => y s 0) τ = -conj (deriv (fun s => y s 1) τ)
  f3 : deriv (fun s => y s 2) τ = -conj (deriv (fun s => y s 2) τ)

/-- reflection about `τ`: `q_k(2τ - t) = conj q_{1-k}(t)` -/
noncomputable def Rp (τ : ℝ) (y : ℝ → Fin 3 → ℂ) : ℝ → Fin 3 → ℂ :=
  fun t k => conj (y (2 * τ - t) (sw01 k))

/-- The solution reflected through the origin with reversed time. -/
noncomputable def Zf (τ : ℝ) (y : ℝ → Fin 3 → ℂ) : ℝ → Fin 3 → ℂ :=
  fun t => if t ≤ τ then y t else Rp τ y t

/-- The solution extended by the symmetries. -/
noncomputable def Qf (τ : ℝ) (y : ℝ → Fin 3 → ℂ) : ℝ → Fin 3 → ℂ :=
  fun t => Shn τ ⌊t / (2 * τ)⌋ (Zf τ y) t

variable {τ ε : ℝ} {y : ℝ → Fin 3 → ℂ}

@[simp] lemma sw01_0 : sw01 0 = 1 := rfl
@[simp] lemma sw01_1 : sw01 1 = 0 := rfl
@[simp] lemma sw01_2 : sw01 2 = 2 := rfl
@[simp] lemma sw12_0 : sw12 0 = 0 := rfl
@[simp] lemma sw12_1 : sw12 1 = 2 := rfl
@[simp] lemma sw12_2 : sw12 2 = 1 := rfl
@[simp] lemma rot_0 : rot 0 = 1 := rfl
@[simp] lemma rot_1 : rot 1 = 2 := rfl
@[simp] lemma rot_2 : rot 2 = 0 := rfl
@[simp] lemma rots_0 : rot.symm 0 = 2 := rfl
@[simp] lemma rots_1 : rot.symm 1 = 0 := rfl
@[simp] lemma rots_2 : rot.symm 2 = 1 := rfl

lemma Rp_eq (τ : ℝ) (y : ℝ → Fin 3 → ℂ) :
    Rp τ y = fun s k => conj ((fun s k => (fun s => y (2 * τ - s)) s (sw01 k)) s k) := rfl

lemma Rp_sol (h : ArcData τ ε y) : ∀ t ∈ Ioo (τ - ε) (2 * τ + ε), IsSolAt (Rp τ y) t := by
  intro t ht
  rw [Rp_eq]
  exact isSolAt_conj (isSolAt_perm sw01 (isSolAt_reflect _ (h.sol _ ⟨by linarith [ht.2],
      by linarith [ht.1]⟩)))

lemma lift_Rp (τ : ℝ) (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (Rp τ y) t = (fun k => conj ((lift y (2 * τ - t)).1 (sw01 k)),
      fun k => -conj ((lift y (2 * τ - t)).2 (sw01 k))) := by
  rw [Rp_eq, lift_conj, lift_perm, lift_reflect]
  simp

lemma lift_Rp_tau (h : ArcData τ ε y) : lift (Rp τ y) τ = lift y τ := by
  rw [lift_Rp, show 2 * τ - τ = τ by ring]
  simp only [lift, Prod.mk.injEq]
  constructor
  · funext k; fin_cases k
    · simp [h.f0]
    · simp [h.f0]
    · simp only [Fin.reduceFinMk, sw01_2, Fin.isValue]; rw [← h.f1]
  · funext k; fin_cases k
    · simp [h.f2]
    · simp [h.f2]
    · simp only [Fin.reduceFinMk, sw01_2, Fin.isValue]; exact h.f3.symm

lemma y_eq_Rp (h : ArcData τ ε y) : ∀ t ∈ Ioo (τ - ε) (τ + ε), lift y t = lift (Rp τ y) t := by
  have := h.tau_pos; have := h.eps_pos
  refine sol_unique (fun t ht => h.sol t ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht => Rp_sol h t ⟨ht.1, by linarith [ht.2]⟩) ⟨by linarith,
        by linarith⟩ (lift_Rp_tau h).symm

lemma Zf_eq_y (h : ArcData τ ε y) : ∀ t ∈ Ioo (-ε) (τ + ε), Zf τ y t = y t := by
  intro t ht
  unfold Zf
  split_ifs with hle
  · rfl
  · have := h.eps_pos
    exact (congrArg Prod.fst (y_eq_Rp h t ⟨by linarith, ht.2⟩)).symm

lemma Zf_eq_Rp (h : ArcData τ ε y) : ∀ t ∈ Ioi (τ - ε), Zf τ y t = Rp τ y t := by
  intro t ht
  unfold Zf
  split_ifs with hle
  · have := h.eps_pos
    exact congrArg Prod.fst (y_eq_Rp h t ⟨ht, by linarith⟩)
  · rfl

lemma Zf_sol (h : ArcData τ ε y) : ∀ t ∈ Ioo (-ε) (2 * τ + ε), IsSolAt (Zf τ y) t := by
  intro t ht
  have := h.eps_pos; have := h.tau_pos
  by_cases ht' : t < τ + ε
  · have he : y =ᶠ[𝓝 t] Zf τ y := by
      filter_upwards [Ioo_mem_nhds ht.1 ht'] with s hs
      exact (Zf_eq_y h s hs).symm
    exact isSolAt_congr he (h.sol t ⟨ht.1, ht'⟩)
  · have ht'' : τ - ε < t := by linarith
    have he : Rp τ y =ᶠ[𝓝 t] Zf τ y := by
      filter_upwards [Ioi_mem_nhds ht''] with s hs
      exact (Zf_eq_Rp h s hs).symm
    exact isSolAt_congr he (Rp_sol h t ⟨ht'', ht.2⟩)

lemma lift_Zf_zero (h : ArcData τ ε y) : lift (Zf τ y) 0 = lift y 0 := by
  have := h.eps_pos; have := h.tau_pos
  apply lift_congr
  filter_upwards [Ioo_mem_nhds (show -ε < 0 by linarith) (show (0 : ℝ) < τ + ε by linarith)] with s
      hs
  exact Zf_eq_y h s hs

lemma lift_Zf_two (h : ArcData τ ε y) : lift (Zf τ y) (2 * τ) = lift (Rp τ y) (2 * τ) := by
  have := h.eps_pos; have := h.tau_pos
  apply lift_congr
  filter_upwards [Ioi_mem_nhds (show τ - ε < 2 * τ by linarith)] with s hs
  exact Zf_eq_Rp h s hs

lemma Zf_eq_Sh (h : ArcData τ ε y) :
    ∀ t ∈ Ioo (2 * τ - ε) (2 * τ + ε), lift (Zf τ y) t = lift (Shn τ 1 (Zf τ y)) t := by
  have := h.eps_pos; have := h.tau_pos
  refine sol_unique (t₀ := 2 * τ) (fun t ht => Zf_sol h t ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht => isSolAt_Shn τ 1 (Zf_sol h _ ⟨by push_cast; linarith [ht.1],
        by push_cast; linarith [ht.2]⟩))
    ⟨by linarith, by linarith⟩ ?_
  rw [lift_Zf_two h, lift_Shn, lift_Rp]
  simp only [Int.cast_one, mul_one, sub_self]
  rw [lift_Zf_zero h]
  simp only [sg, Int.not_even_one, ite_false]
  have hr : ∀ k : Fin 3, (rot ^ (-1 : ℤ)) k = rot.symm k := fun k => by simp
  simp only [hr, Prod.mk.injEq]
  constructor
  · funext k; fin_cases k
    · simp [lift, h.i1]
    · simp [lift, h.i0]
    · simp [lift, h.i1]
  · funext k; fin_cases k
    · simp [lift, h.i2]
    · simp [lift]
    · simp [lift, h.i2]

end Figure8
