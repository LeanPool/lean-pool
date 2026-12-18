/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Graph
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Application
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The two arithmetic inputs to graph extraction -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open Chowla.MarkedArithmetic Real

variable {S T : Finset ℕ} {ε p B P Y Z H L r : ℝ} {X h j d c M n : ℕ}

theorem blockMass_sub (S T : Finset ℕ) (j h x : ℕ) :
    blockMass S T j h x - h = ∑ i ∈ range h, (ν S j (x + i) * mark T (x + i) - 1) := by
  rw [blockMass, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_sub_distrib]
  simp [weight]

/-- The first arithmetic input is the joint sliding estimate. -/
theorem select_joint {f : ℕ → ℕ → ℂ} (hh : 0 < h) (he : 0 < ε)
    (hf : ∀ x ∈ Ico X (2 * X), UnitTest (f x))
    (hc : ε * X * h ≤ ∑ x ∈ Ico X (2 * X), ‖score S T j h x (f x)‖)
    (hε : 40 * exp (-p / 16) ≤ ε)
    (hm : (∑ x ∈ Ico X (X + X), |∑ i ∈ range h, (ν S j (x + i) * mark T (x + i) - 1)|)
      ≤ 5 * X * h * exp (-p / 16)) :
    ∃ V ⊆ Ico X (2 * X), (ε / 4) * height X h ≤ V.card ∧
      Blocks X h (fun x : V => x.val) ∧ ∀ x ∈ V, Good S T j h f ε x := by
  apply select_blocks hh he hf hc
  simp_rw [blockMass_sub, two_mul]
  refine hm.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hε (show 0 ≤ (X : ℝ) * h by positivity)]

variable {ι : Type*} {f : ι → ℕ → ℂ}

/-- Every local piece of a labelled product admits a cyclic test. -/
def PairTests (T : Finset ℕ) (d c M : ℕ) (p B : ℝ) (f : ι → ℕ → ℂ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ (i l : ι) (x : ℕ),
    AllowedOn d c M p B x (pair (f i) (f l) a b)

/-- Specialize the inner sliding estimate to the two varying labels.
The vertices may change from one starting point to the next. -/
theorem PairTests.discrepancy (hf : PairTests T d c M p B f)
    (hm : ∀ (g : ℕ → ℕ → ℂ), (∀ x ∈ Ico 0 (0 + n), AllowedOn d c M p B x (g x)) →
      (∑ x ∈ Ico 0 (0 + n), ‖∑ i ∈ range M, ((ν S j (x + i) - 1 : ℝ) : ℂ) * g x (x + i)‖)
        ≤ 5 * n * M * exp (-p / 16)) :
    Discrepancy S T j n M f (5 * exp (-p / 16)) := by
  intro a ha b hb i l
  have hs := hm (fun x => pair (f (i x)) (f (l x)) a b)
    (fun x _ => hf a ha b hb (i x) (l x) x)
  rw [zero_add, show Ico 0 n = range n by ext i; simp] at hs
  exact hs.trans_eq (by ring)

theorem PairTests.extract [Fintype ι] {Q δ σ : ℝ} {z : ι → ℕ}
    (a : Scale X h Q) (b : Blocks X h z) (g : Primes S T Q)
    (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 < δ) (hσ : 0 < σ) (hv : δ * height X h ≤ Fintype.card ι)
    (hb : ∀ i, σ * h ≤ ‖score S T j h (z i) (f i)‖)
    (ht : PairTests T d c (step h Q) p B f)
    (hm : ∀ (w : ℕ → ℕ → ℂ), (∀ x ∈ Ico 0 (0 + length X Q),
        AllowedOn d c (step h Q) p B x (w x)) →
      (∑ x ∈ Ico 0 (0 + length X Q), ‖∑ i ∈ range (step h Q),
        ((ν S j (x + i) - 1 : ℝ) : ℂ) * w x (x + i)‖) ≤ 5 * length X Q * step h Q * exp (-p / 16))
    (hk : 128 * (5 * exp (-p / 16)) ≤ (δ * σ / 100) ^ 2)
    (hn : 4 ≤ (δ * σ / 100) ^ 2 * T.card) :
    ∃ E, Graph E z f T X h Q ((δ * σ / 100) ^ 2 / 4) :=
  extract_per_vertex a b g hf hu hδ hσ hv hb (ht.discrepancy hm) hk hn

end Chowla.MarkedGraph
