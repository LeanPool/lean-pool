/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Small
public import LeanPool.OrdinaryChowla.Minimax.Room
public import LeanPool.OrdinaryChowla.Witness.Stages
public import LeanPool.OrdinaryChowla.Raising.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The large-prime approximation at every level of the walk

Only two distinct orders of the inverse theorem occur. Their geometric
bounds can therefore be imposed at the same base length. The admissible
triple-logarithm exponent is chosen before the prime band and the level.
-/

@[expose] public section
noncomputable section
open Finset Filter Real

namespace Chowla.Minimax
open Levels Wave Law Raise
open Ladder (triple)
open Chowla.Witness (stageOrder stageOrder_ge_two)

/-- The two numerical tolerances required of the geometric comparison. -/
def StageLift (W : Waves) (G : TestFamily) (s H B j : ℕ) (q : ℝ) : Prop :=
  let N := B * (H * B ^ j)
  LiftPairing W (primes B) N (tests N (G s q))
    (sparseSize (exp (-q))) (exp (-q) / 20) (exp (-q) / (40 * exp (2 * q)))

/-- Geometry is independent of the center, narrow prime subband and weights. -/
def LargeLift (W : Waves) (G : TestFamily) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ a : ℝ, 0 < a ∧
    ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, 0 < B →
      (H : ℝ) ^ (1 / 20 : ℝ) ≤ log B → log B ≤ (H : ℝ) ^ (1 / 10 : ℝ) →
      ∀ j : ℕ, (j : ℝ) + 4 ≤ Raise.scale H →
      ∀ q : ℝ, 2 ≤ q → q ≤ triple H ^ a → StageLift W G s H B j q

variable {A : Source} {s C H B j : ℕ} {P : Finset ℕ}
  {Z ξ z q : ℝ} {G : TestFamily}

/-- Combining a witness at a fixed precision with the comparison at that precision. -/
theorem large_stage (h : Large H B P Z ξ z) (hH : 2 ≤ H)
    (hq : z ≤ q) (hb : ∀ u, G s q u → ∀ i, ‖u i‖ ≤ 1)
    (hw : Witness A.system P (B * (H * B ^ j)) (reciprocal P)
      (tests (B * (H * B ^ j)) (G s q)) (exp (-z)) (exp (-q)))
    (hl : StageLift A.system G s H B j q) :
    Approximation A.system P (H * B ^ (j + 1)) (exp (-z)) := by
  have hh (p : P) : ((primes B).card : ℝ) * reciprocal P p ≤ exp (2 * q) :=
    (h.cap p).trans (exp_le_exp.mpr (by linarith only [hq]))
  have hn (p : ℕ) (hp : p ∈ P) : p ≤ B * (H * B ^ j) :=
    (mem_primes.mp (h.sub hp)).1.2.le.trans
      ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (hH.trans (h.length_large j))))
  rw [show H * B ^ (j + 1) = B * (H * B ^ j) by ring]
  intro K hK
  exact calibrated h.nonempty h.sub h.prime hn A.relative hh (exp_pos _)
    (exp_pos _) (tests_bound hb) hw hl hK

/-- A uniform power bound on the complexity of the detected nilsequence. -/
def StageWitness (A : Source) (G : TestFamily) (s C : ℕ) : Prop :=
  ∀ {B H j : ℕ} {P : Finset ℕ} {z : ℝ}, 100 ≤ z →
    exp ((z + C) ^ C) ≤ H → H ^ 2 ≤ B → P ⊆ primes B →
    (∀ p, ((primes B).card : ℝ) * reciprocal P p ≤ exp (2 * z)) →
    Witness A.system P (B * (H * B ^ j)) (reciprocal P)
      (tests (B * (H * B ^ j)) (G (stageOrder s j - 1) ((z + C) ^ C)))
      (exp (-z)) (exp (-((z + C) ^ C)))

theorem large_approx_of_witness (hs : 2 ≤ s) (hC : 2 ≤ C)
    (hb : ∀ k q u, G k q u → ∀ i, ‖u i‖ ≤ 1)
    (hw : StageWitness A G s C) (hl : LargeLift A.system G) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → LargeApprox A.system c := by
  have hk (i : ℕ) : 1 ≤ stageOrder s i - 1 :=
    Nat.sub_le_sub_right (stageOrder_ge_two hs i) 1
  obtain ⟨a₀, ha₀, h₀⟩ := hl _ (hk 0)
  obtain ⟨a₁, ha₁, h₁⟩ := hl _ (hk 1)
  obtain ⟨t, ht, ht'⟩ := inverse_room hC ha₀ ha₁
  refine ⟨t, ht, ?_⟩
  intro c hc hc'
  filter_upwards [eventually_ge_atTop 2, base_square, h₀, h₁, ht' c hc hc']
    with H hH hB h₀' h₁' hh
  intro B P Z ξ h j hj
  let z := triple H ^ c
  let q := (z + C) ^ C
  have hz : 100 ≤ z := h.height
  have hzq : z ≤ q :=
    (le_add_of_nonneg_right (Nat.cast_nonneg C)).trans
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) C]) (by omega))
  have hq : 2 ≤ q := (by norm_num : (2 : ℝ) ≤ 100).trans (hz.trans hzq)
  have hstage : StageLift A.system G (stageOrder s j - 1) H B j q := by
    cases j with
    | zero => exact h₀' _ h.base h.lower h.upper _ hj q hq hh.1
    | succ j =>
      have he : stageOrder s (j + 1) = stageOrder s 1 := by simp [stageOrder]
      rw [he]
      exact h₁' _ h.base h.lower h.upper _ hj q hq hh.2.1
  have hw' := hw (j := j) hz hh.2.2 (hB B h.base h.lower) h.sub h.cap
  intro K hK
  exact large_stage h hH hzq (hb _ _) hw' hstage hK

end Chowla.Minimax
