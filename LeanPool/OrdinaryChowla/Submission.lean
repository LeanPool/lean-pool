/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Main
meta import LeanPoolLinters.Challenge

/-! # Ordinary Chowla and local uniformity -/

challenge_pair

open Filter ArithmeticFunction OrdinaryChowla
open scoped Topology Asymptotics

public theorem problem_shifts :
    ∀ (s : Finset ℕ), s.Nonempty →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ∏ h ∈ s, (liouville (n + 1 + h) : ℝ)) / (N : ℝ))
        atTop (𝓝 0) :=
  _root_.OrdinaryChowla.shifts

public theorem problem_patternsInProgression :
    ∀ (s : Finset ℤ) (ε : ℤ → ℤ), (∀ i ∈ s, ε i = 1 ∨ ε i = -1) →
    ∀ (a d : ℤ), 0 < d →
      Tendsto (fun x : ℝ =>
        let I := (Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ => (n : ℤ) ≡ a [ZMOD d]
        ((I.filter fun n : ℕ => ∀ i ∈ s, liouville ((n : ℤ) + i).toNat = ε i).card : ℝ) / I.card)
        atTop (𝓝 (((2 : ℝ) ^ s.card)⁻¹)) :=
  _root_.OrdinaryChowla.patternsInProgression

public theorem problem_affineRealCutoff :
    ∀ {k m : ℕ}, 0 < k → ∀ (a : Fin k → ℕ) (b : Fin k → ℤ),
      (∀ i, 0 < a i) →
      (∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i) →
      ∀ (s : Finset (Fin k)) (r : Fin k → ℕ), (∀ i ∈ s, Odd (r i)) →
      ∀ (a' : Fin m → ℕ) (b' : Fin m → ℤ), (∀ j, 0 < a' j) →
      ∀ (e : Fin m → ℕ), (∀ j, Even (e j)) → (∀ j, 0 < e j) →
      ∀ (c : ℤ → ℂ) (d : ℤ), 0 < d → Function.Periodic c d →
      (fun x : ℝ =>
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n *
          (∏ i, if i ∈ s then
            (moebius (((a i : ℤ) * n + b i).toNat) : ℂ) ^ r i
          else (liouville (((a i : ℤ) * n + b i).toNat) : ℂ)) *
          ∏ j, (moebius (((a' j : ℤ) * n + b' j).toNat) : ℂ) ^ e j) =o[atTop]
        (fun x : ℝ => (x : ℂ)) :=
  _root_.OrdinaryChowla.affineRealCutoff

public theorem problem_localCriterionReal :
    (∀ S : Finset ℤ, S.Nonempty →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ∏ h ∈ S,
          (liouville (((n + 1 : ℕ) : ℤ) + h).toNat : ℝ)) / (N : ℝ))
        atTop (𝓝 0)) ↔
    (∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
        (∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊, intervalNorm s H n) / x < ε) :=
  _root_.OrdinaryChowla.localCriterionReal

public theorem problem_localUniformityReal :
    ∀ (s : ℕ), 2 ≤ s → ∀ (H : ℝ → ℕ), Tendsto H atTop atTop →
      (∀ᶠ x in atTop, (H x : ℝ) ≤ x) →
      Tendsto (fun x : ℝ =>
        (∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊, intervalNorm s (H x) n) / x)
        atTop (𝓝 0) :=
  _root_.OrdinaryChowla.localUniformityReal
