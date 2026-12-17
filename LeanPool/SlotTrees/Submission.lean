/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SlotTrees
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Filter Topology SlotTree SlotTree.Bins

public theorem problem_main_explicit :
    (∀ᶠ n in atTop, Realizes n (binCount n)) ∧
      Tendsto (fun n => ((binCount n : ℝ) - (n : ℝ) / 3) / F n) atTop (𝓝 (1 / 4)) :=
  SlotTree.main_explicit

public theorem problem_exact_transfer_real :
    ∀ {k q : ℕ} {B : Type} [Fintype B] {x : B → ℝ} {X Y Z : B → Fin k}
      {s l e : Fin k → ℝ},
      ExactDeficiency s l e q →
      (∀ a, s (X a) + l (Y a) ≤ e (Z a)) →
      (∀ a, 0 ≤ x a) → Marginal x X → Marginal x Y → Marginal x Z →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (C : ℕ) (w : Items k 0 → ℕ), Fintype.card (Items k 0) = 3 * k ∧
          0 < C ∧ TwoThree C w ∧ (∀ i, |(w i : ℝ) / C - 1 / 3| < ε) ∧
          (∀ i j u, Allowed .BP C w (xyz i j u) ↔ s i + l j ≤ e u) ∧
          IsLeast {d | Packs C w d} (k + (q + 7) / 8) ∧
          ∀ M : Model, IsLeast (Costs M C w) (k : ℝ) :=
  SlotTree.exact_transfer_real

public theorem problem_half_integral :
    (∀ q : ℕ, 0 < q → HalfWitness q) ∧ Tendsto pairItems atTop atTop ∧
      Tendsto (fun q : ℕ => (↑((q + 7) / 8 : ℕ) : ℝ) / F (pairItems q)) atTop (𝓝 (1 / 8)) :=
  SlotTree.half_integral

public theorem problem_bit_complexity :
    (∀ᶠ n : ℕ in atTop,
      ∃ (I : Type) (_ : Fintype I) (C : ℕ) (w : I → ℕ) (e : Fin n ≃ I),
        Fintype.card I = n ∧ 0 < C ∧ TwoThree C w ∧ Function.Injective w ∧
        IsLeast {d | Packs C w d} (binCount n) ∧
        (∀ M : Model, IsLeast (Costs M C w) ((n : ℝ) / 3)) ∧
        C = denominator n ((n - 3) / 3) ∧ C < 2 ^ wordBits n ∧
        C.log2 + 1 ≤ 3 * n + 7 ∧ (∀ i, (w i).log2 + 1 ≤ 3 * n + 7) ∧
        (Encoding.record C (w ∘ e)).length = (n + 1) * (3 * n + 8) ∧
        (Encoding.record C (w ∘ e)).length ≤ 8 * n ^ 2) ∧
      Tendsto (fun n => ((binCount n : ℝ) - (n : ℝ) / 3) / F n) atTop (𝓝 (1 / 4)) :=
  SlotTree.bit_complexity

public theorem problem_skiving :
    (∀ᶠ n in atTop, ∀ ε : ℝ, 0 < ε →
      Skiving.Witness n ((n - binCount n) / 2) ε) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) / 3 - ↑((n - binCount n) / 2 : ℕ)) / F n)
      atTop (𝓝 (1 / 8)) :=
  SlotTree.skiving

public theorem problem_exact_volume :
    ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      ∃ p, ExactVolume m p ε ∧ (1 / 8 - δ) * F (3 * m) ≤ (p : ℝ) - m :=
  SlotTree.exact_volume

public theorem problem_exact_volume_skiving :
    ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      ∃ p c, MirrorPair m p c ε ∧ c = (3 * m - p) / 2 ∧
        (1 / 8 - δ) * F (3 * m) ≤ (p : ℝ) - m ∧
        (1 / 16 - δ) * F (3 * m) ≤ (m : ℝ) - c :=
  SlotTree.exact_volume_skiving
