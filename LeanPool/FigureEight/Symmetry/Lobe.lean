/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Symmetry.Arc
import LeanPool.FigureEight.Symmetry.Extension
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar

/-!
# Lobe

(section `Core6` of the figure-eight soundness proof)
-/

@[expose] public section

open ComplexConjugate


open ComplexConjugate Set Filter Topology

namespace Figure8

variable {τ ε : ℝ} {y : ℝ → Fin 3 → ℂ}

lemma Q_add4 (h : ArcData τ ε y) (t : ℝ) (k : Fin 3) :
    Qf τ y (t + 4 * τ) k = Qf τ y t (rot k) := by
  rw [show t + 4 * τ = (t + 2 * τ) + 2 * τ by ring, Q_add h, Q_add h]
  simp only [map_neg, Complex.conj_conj, neg_neg]
  congr 1
  fin_cases k <;> rfl

lemma Q_add6 (h : ArcData τ ε y) (t : ℝ) :
    Qf τ y (t + 6 * τ) 0 = -conj (Qf τ y t 0) := by
  rw [show t + 6 * τ = (t + 4 * τ) + 2 * τ by ring, Q_add h, Q_add4 h]
  rfl

lemma Q_add12 (h : ArcData τ ε y) (t : ℝ) : Qf τ y (t + 12 * τ) 0 = Qf τ y t 0 := by
  rw [show t + 12 * τ = ((t + 4 * τ) + 4 * τ) + 4 * τ by ring, Q_add4 h, Q_add4 h, Q_add4 h]
  rfl

lemma chor_eq (h : ArcData τ ε y) :
    choreography 3 (fun t => Qf τ y t 0) (12 * τ) = Qf τ y := by
  funext t k
  simp only [choreography]
  fin_cases k
  · simp
  · simp only [Fin.mk_one, Nat.cast_one, one_mul, Nat.cast_ofNat]
    rw [show t + 12 * τ / 3 = t + 4 * τ by ring, Q_add4 h]; rfl
  · simp only [Fin.reduceFinMk, Nat.cast_ofNat]
    rw [show t + 2 * (12 * τ) / 3 = (t + 4 * τ) + 4 * τ by ring, Q_add4 h, Q_add4 h]; rfl

lemma Q_isSolution (h : ArcData τ ε y) : IsSolution (choreography 3 (fun t => Qf τ y t 0) (12 * τ))
    := by
  rw [chor_eq h]
  refine ⟨fun t i j hij => (Q_sol h t).1 i j hij, fun i => ?_, fun t i => (Q_sol h t).2.2 i⟩
  rw [contDiff_iff_contDiffAt]
  exact fun t => (Q_sol h t).2.1 i

/-! ### the six pieces of the right lobe -/

lemma lift_Q_y (h : ArcData τ ε y) : ∀ s ∈ Icc 0 τ, lift (Qf τ y) s = lift y s := by
  intro s hs
  have hτ := h.tau_pos; have hε := h.eps_pos
  rw [lift_Q_Z h s ⟨hs.1, by linarith [hs.2]⟩]
  apply lift_congr
  filter_upwards [Ioo_mem_nhds (show -ε < s by linarith [hs.1]) (show s < τ + ε by linarith [hs.2])]
    with u hu
  exact Zf_eq_y h u hu

lemma lift_Q_refl (h : ArcData τ ε y) : ∀ s ∈ Icc 0 τ, lift (Qf τ y) (2 * τ - s) =
    (fun k => conj ((lift y s).1 (sw01 k)), fun k => -conj ((lift y s).2 (sw01 k))) := by
  intro s hs
  have hτ := h.tau_pos; have hε := h.eps_pos
  rw [lift_Q_Z h _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  have : lift (Zf τ y) (2 * τ - s) = lift (Rp τ y) (2 * τ - s) := by
    apply lift_congr
    filter_upwards [Ioi_mem_nhds (show τ - ε < 2 * τ - s by linarith [hs.2])] with u hu
    exact Zf_eq_Rp h u hu
  rw [this, lift_Rp, show 2 * τ - (2 * τ - s) = s by ring]

end Figure8
