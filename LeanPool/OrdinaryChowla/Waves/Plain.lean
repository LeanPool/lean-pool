/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.Exit
public import LeanPool.OrdinaryChowla.Ladder.Limit
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unmarked local uniformity at one length -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Ladder

theorem Source.phased (A : Source) : Phased A.system := by
  rintro a ⟨w, hw, rfl⟩ t ht
  exact A.mem_system (Source.Piece.phase hw ht)

variable {W : Waves} {u h H x : ℕ} {b X : ℝ}

theorem peak_envelope (W : Waves) (u h : ℕ) :
    Sliding.Envelope W plain u h (peak W u h) := by
  intro a ha l r hl hr
  let f := cut l r a
  have hf : On u h f := by
    intro n hn
    have hv : l < n ∧ n ≤ r := by
      by_contra! hv
      simp [f, cut] at hn
      omega
    omega
  have he : corr plain a (Ioc l r) = corr plain f (Ico u (u + h)) := by
    unfold corr
    rw [← sum_subset (s₁:=Ioc l r) (s₂:=Ico u (u + h)) (by
      intro n hn
      rw [mem_Ioc] at hn
      rw [mem_Ico]
      omega) (fun n _ hn => by simp [f, cut, show ¬(l < n ∧ n ≤ r) from mt mem_Ioc.mpr hn])]
    exact sum_congr rfl fun n hn => by simp [f, cut, mem_Ioc.mp hn]
  rw [he]
  refine le_csSup ?_ ⟨f, W.restrict l r ha, hf, rfl⟩
  refine ⟨(h : ℝ), ?_⟩
  rintro v ⟨g, hg, -, rfl⟩
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (1 : ℝ)) fun n _ => ?_).trans (by simp)
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (W.bound hg n)).trans (by
    simpa [plain] using Law.abs_L n)

theorem sum_peak_nat (hx : 0 < x) (hh : 0 < h) (hm : Ladder.mean W x h ≤ b) :
    ∑ u ∈ Ico x (2 * x), peak W u h ≤ (x : ℝ) * h * b := by
  unfold Ladder.mean at hm
  rw [div_le_iff₀ (by positivity), mul_comm b] at hm
  exact hm

theorem sum_peak_real (hx : (h : ℝ) ≤ X) (hh : 0 < h) (hb : 0 ≤ b)
    (hm : ∀ x : ℕ, h ≤ x → Ladder.mean W x h ≤ b) :
    ∑ u ∈ points X (2 * X), peak W u h ≤ X * h * (2 * b) := by
  let x := ⌈X⌉₊
  have hX : (1 : ℝ) ≤ X := by
    exact (show (1 : ℝ) ≤ h by exact_mod_cast hh).trans hx
  have hx' : h ≤ x := by exact_mod_cast hx.trans (Nat.le_ceil X)
  have hi : ⌈2 * X⌉₊ ≤ 2 * x :=
    Nat.ceil_le.mpr (by push_cast; exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  refine (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl x) hi)
    (fun i _ _ => peak_nonneg W i h)).trans ?_
  refine (sum_peak_nat (hh.trans_le hx') hh (hm x hx')).trans ?_
  have hu : (x : ℝ) ≤ 2 * X := by
    unfold x
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X)]
  rw [show X * h * (2 * b) = 2 * X * h * b by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg h)) hb

theorem plain_best (hh : 0 < H) (hb : 0 ≤ b)
    (hm : ∀ x : ℕ, 3 * H ≤ x → Ladder.mean W x (3 * H) ≤ b) :
    ∀ᶠ Y : ℝ in atTop, best W plain Y H 3 ≤ 768 * b := by
  filter_upwards [eventually_ge_atTop (48 * (H : ℝ))] with Y hy
  have he : Sliding.Estimate W plain Y (3 * H) (2 * b) := by
    refine ⟨fun u => peak W u (3 * H), fun u => peak_nonneg ..,
      fun u _ => peak_envelope W u (3 * H), fun X hx _ => ?_⟩
    exact sum_peak_real (by push_cast; linarith) (by positivity) hb hm
  refine best_le fun a ha hw => (Complex.re_le_norm _).trans ?_
  have h := he.aligned hh (by linarith) (by positivity) hw le_rfl ha
  linarith

/-- Uniform decay of the normalized mean peak over growing interval lengths. -/
def Local (W : Waves) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ D : ℕ, ∀ x h : ℕ, D ≤ h → h ≤ x → Ladder.mean W x h ≤ b

theorem plain_of_local {A : Source} (h : Local A.system) : PlainDecay A := by
  intro ε hε
  obtain ⟨D, hd⟩ := h (ε / 768) (by positivity)
  refine ⟨D + 1, by omega, ?_⟩
  filter_upwards [plain_best (H := D + 1) (by omega) (by positivity : 0 ≤ ε / 768)
    (fun x hx => hd x _ (by omega) hx)] with Y hy
  linarith

theorem local_of_ladder {A : Source} {c : ℝ} {N : ℕ} (hc : 0 < c) (hc' : c < 1)
    (he : Early A.system c N) (ht : TerminalSupply A.system c) : Local A.system := by
  intro b hb
  obtain ⟨a, η, C, J, ha, hη, hC, hJ, hl⟩ := ht b hb
  exact Ladder.uniform hc hc' A.phased he hb ha hη hC hJ hl

end Chowla.Wave
